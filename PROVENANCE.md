# Review and source history

The three AI reviewers Neon, Carbon and Fable assessed the same frozen manuscript and Lean package on 12 December 2026. All three found the statement faithful and the two conditional proofs, relative consistency argument and both directions of the Lebesgue criterion valid as written. They reported successful builds, axiom checks and kernel replays. Fable additionally checked a separate restatement of the question and of Martin’s axiom in Lean. These were AI checks of a candidate solution. Human expert review and independent replication are welcome.

## What changed for publication

* The three Lean modules, toolchain and Lake files are byte-for-byte identical to review version 1. The [source map](SOURCES.md) identifies the changes that had already been made to the upstream question for the standalone build.
* The paper now spells out the countability of the indices of nonzero losses, countable subadditivity, the empty join, the use of a σ-linked partial order, and the convention for Martin’s axiom. Section 5 makes the Borel construction, the choice of a cofinal index and the lower-bound induction explicit.
* The source notes distinguish downward calibre from the finite-intersection version of precalibre. The new README and this record replace the instructions for private review. The verifier now expects this file and uses only local Lake packages or an explicit `--packages` path.

The reports refer to the frozen version. The publication edits and new citations have not had a further round of review by those readers. The [release manifest](SHA256SUMS) describes the files here.

## Frozen identifiers

| Object in version 1 | SHA-256 |
| --- | --- |
| Review manifest | `11dcb17986817b1bf5b7428cf68ce61f73263492bee70353390179be00fec53a` |
| Manuscript | `6f137596460d8ac8be289fb6ecdb44c9e8d152c74ad546517c2ccd6deccc9f85` |
| Question.lean | `c026d0d3feefe93f2175b7ab34a3e9d7c8cdfa93b604e1ec49b88892b9dcb809` |
| BroadSets.lean | `fdc0529e94d4e4602c8ac50c757c90fbe060d37181bc968cd9c69c456ac80432` |
| BroadReview.lean | `1165773a6d25ef8a45aa0873f07aaf89ef50a8ad0410d2e5beffa8a2290a8da8` |
