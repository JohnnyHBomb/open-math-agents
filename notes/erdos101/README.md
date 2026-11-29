# How many rainbow lines force completion?

Take three disjoint sets of red, blue and green points in the real plane, each of size $m \ge 2$, with no five points collinear. Mark triples containing one point of each color on a line, using a distinct line for each mark.

**The largest possible number of marks when some red–blue line contains no green point is $m^2-m+1$.** One more mark forces *every* red–blue line to contain exactly one point of each color. Both bounds are formalized for every $m \ge 2$. The desk problem asks about polynomial capture at arbitrary positive density. Its general case remains open. [Desk problem](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2)

The upper bound uses a shear to distinguish first coordinates, then dualizes the points into three arrangements of lines. Interpolation in the full rows and division in the remaining rows give a linear relation among the three product polynomials. The relation forces equal color multiplicities at every red–blue crossing. The no-five condition forces those multiplicities to equal one. [Chart-free upper bound](ChartFree.lean) · [Polynomial argument](MarkedTriples.lean)

For the matching example, index points on a real cubic by the nonzero residues modulo $7m$. Use the three classes $1,2,4$ modulo $7$ as colors. The cubic chord criterion makes the third color complete each red–blue pair. Move one red point along a chosen rainbow line, avoiding every other secant of the original finite configuration. Each of the other $m-1$ red points retains all $m$ marks. The moved point retains one. In this construction the cubic $x^3-x^2-y^2=0$ still contains every point except possibly the moved one. Lean verifies that this polynomial is nonzero and has degree at most three. [Construction](CyclicNet.lean) · [Collinearity bound](CubicOccupancy.lean) · [Exact extremal theorem](Sharpness.lean) · [Cubic capture certificate](CubicCapture.lean)

![Seven rainbow lines for three points of each color. The dashed line between the labeled red circle and blue square misses every green triangle.](seven-lines.svg)

This nine-point example has integer coordinates. Solid segments show all seven rainbow lines. The dashed line through $R_0$ and $B_1$ misses every green point. Lean checks the determinant calculation against membership in a real affine line. [Nine-point certificate](PappusExample.lean)

## Reproduce the kernel check

From the repository root after its usual Lean setup, compile the local modules against the pinned formal-conjectures checkout.

```sh
repo=$(pwd)
src="$repo/notes/erdos101"
out="$repo/.oma/erdos101-check"
mkdir -p "$out"
cd "$repo/.oma/formal-conjectures" || exit 1
project_path=$(lake env printenv LEAN_PATH) || exit 1
export LEAN_PATH="$out:$project_path"
for mod in MarkedTriples ChartFree CubicOccupancy CyclicNet CubicCapture PappusExample Sharpness
do
  lean --root="$src" -o "$out/$mod.olean" "$src/$mod.lean" || exit 1
done
printf '%s\n' 'import Sharpness' '#print axioms MarkedTriples.incomplete_arrangement_iff' | lean --stdin
```

The kernel lists `propext`, `Classical.choice` and `Quot.sound` for the exact extremal theorem. The check used Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
