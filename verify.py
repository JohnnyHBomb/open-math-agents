"""Check the published sources and rebuild the three modules with a prepared Mathlib. Install the pinned Lean toolchain before running."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
ORIGINAL_QUESTION = "943db10624ecb6acab06366303e37cd95023c6f6691b3916b21734be9a78afa2"
ORIGINAL_PROOF = "261cbfa7f9ad3594ccbc5f6dab2a1c116673528091c829c89ae0815aea9a18e7"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "4.33.1"
MODULES = ("Question", "BroadSets", "BroadReview")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Broad." + x for x in (
        "tiny refine_list split thin thin_seq schedule build hit underCH condensation "
        "directed_bound lower_bound no_broad Lebesgue.instComplete Lebesgue.valid "
        "Lebesgue.atomless Lebesgue.mesh Lebesgue.ccc underMA"
    ).split()
} | {"Inspection.same", "Inspection.yes", "Inspection.no"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(command, cwd=ROOT, env=None, timeout=180):
    proc = subprocess.run(command, cwd=cwd, env=env, text=True, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"{command[0]} failed ({proc.returncode})\n{proc.stdout}")
    return proc.stdout.strip()


def check_files():
    """Verify the files, then reverse the two documented source adaptations in memory."""
    entries = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(name not in entries and (name == ".gitignore" or
                re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", name)),
                f"Invalid or duplicate file name {name}")
        data = (ROOT / name).read_bytes()
        require(sha256(data).hexdigest() == expected, f"File changed: {name}")
        entries.add(name)
    needs = {name + ".lean" for name in MODULES} | {
        ".gitignore", "verify.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "BroadSets.md",
        "PROVENANCE.md", "README.md", "SOURCES.md", "LICENSE.upstream", "NOTICE.upstream",
    }
    require(entries == needs, f"Manifest discrepancy: {entries ^ needs}")
    q = (ROOT / "Question.lean").read_bytes().decode()
    q = q.split("\n", 2)[2].replace("def Assertion : Prop :=", "theorem main :")
    q = q.replace("sSup S = sSup B\n\nend", "sSup S = sSup B := by\n  sorry\n\nend")
    require(sha256(q.encode()).hexdigest() == ORIGINAL_QUESTION, "Registered statement mismatch")
    proof = (ROOT / "BroadSets.lean").read_bytes().decode()
    proof = proof.replace("import Question", "import OMAStatements.S_mo_497795")
    proof = proof.replace("OMA.S_mo_497795.Assertion", "type_of% @OMA.S_mo_497795.main")
    require(sha256(proof.encode()).hexdigest() == ORIGINAL_PROOF, "Original proof mismatch")
    return len(entries)


def package_dir(explicit):
    if explicit:
        return Path(explicit).expanduser().resolve()
    if (ROOT / ".lake/packages/mathlib").is_dir():
        return ROOT / ".lake/packages"
    raise ValueError("No Mathlib cache found. See README.md or pass --packages /path/to/.lake/packages")


def dependencies(directory):
    entries = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    require(any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in entries),
            "Unexpected Mathlib pin")
    paths = []
    for p in reversed(entries):
        work = directory / p["name"]
        require(work.is_dir(), f"Missing dependency {work}")
        actual = run(["git", "rev-parse", "HEAD"], cwd=work, timeout=15)
        require(actual == p["rev"], f"{work.name} expected {p['rev']}, got {actual}")
        lib = work / ".lake/build/lib/lean"
        if p["name"] == "mathlib":
            require((lib / "Mathlib.olean").is_file(), "Prepare Mathlib with lake exe cache get")
        if lib.is_dir():
            paths.append(str(lib.resolve()))
    print(f"Checked {len(entries)} dependency revisions including Mathlib {MATHLIB}")
    return paths


def audit(log):
    found = set()
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(m and m[1] not in found, f"Unexpected Lean output: {line}")
        found.add(m[1])
        deps = set(m[2].split(", ")) if m[2] else set()
        require(deps <= ALLOWED, f"{m[1]} depends on {deps - ALLOWED}")
    require(found == EXPECTED, f"Missing or unexpected audits: {found ^ EXPECTED}")
    print(log)
    return len(found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="check hashes and source correspondence")
    parser.add_argument("--packages", help="prepared Lake packages directory")
    args = parser.parse_args()
    start = monotonic()
    print(f"Verified {check_files()} release files and both original SHA-256 hashes", flush=True)
    if args.source_only:
        return
    paths = dependencies(package_dir(args.packages))
    # Select the actual binary before moving the build to an empty directory.
    prefix = Path(run(["lean", "--print-prefix"], timeout=30))
    lean = prefix / "bin/lean"
    checker = prefix / "bin/leanchecker"
    version = run([lean, "--version"], timeout=15)
    require(f"version {LEAN}," in version, f"Expected Lean {LEAN}, got {version}")
    print(version, flush=True)
    with TemporaryDirectory(prefix="broad-review-") as temp:
        env = os.environ.copy()
        # leanchecker invokes lean by name while working outside the Lake tree.
        env["PATH"] = str(prefix / "bin") + os.pathsep + os.environ.get("PATH", "")
        env["LEAN_PATH"] = os.pathsep.join([temp, *paths, str(prefix / "lib/lean")])
        # No existing project oleans or Left to Solve imports are on this path.
        for module in MODULES:
            print(f"Compiling {module}", flush=True)
            src = module + ".lean"
            (Path(temp) / src).write_bytes((ROOT / src).read_bytes())
            result = run([lean, "-DautoImplicit=false", "-o", module + ".olean", src],
                         cwd=temp, env=env)
            if module == "BroadReview":
                count = audit(result)
            else:
                require(not result, f"Unexpected diagnostics for {module}\n{result}")
        for module in MODULES:
            log = run([checker, "-v", module], cwd=temp, env=env)
            require(log == "replaying " + module, f"Unexpected replay result for {module}\n{log}")
            print(log, flush=True)
    check_files()
    print(f"PASS: {count} axiom audits, {len(MODULES)} kernel replays, {monotonic()-start:.1f}s")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"FAIL: {error}")
