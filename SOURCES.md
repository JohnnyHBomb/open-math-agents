# Evidence and scope

## The problem

* [erz, MathOverflow 497795](https://mathoverflow.net/questions/497795/uncountably-broad-sets-in-boolean-algebras). We address the final block question. Example 2 states the Lebesgue-algebra result under CH and the final sentence confirms the small-member condition there. The post also asks about earlier terminology. We make no claim to settle that historical question.
* [Left to Solve entry](https://lefttosolve.com/p/mo-497795) and [exact Lean statement in the pinned tree](https://github.com/lefttosolve2/open-math-agents/blob/294197a77e1bd430e6339830195952a35973009b/statements/mo-497795.lean). The Lean statement, contributed by @deepqntm, explicitly requires nontriviality. The family need only have its own supremum as the common join.
* The form of Martin’s axiom used in §3 allows at most $\aleph_1$ dense sets. Under the usual convention, unqualified MA covers **fewer than continuum** dense sets. The application needs a model where the continuum is strictly larger than $\aleph_1$.

## Related results and terminology

* **The countable case.** Veličković, [*CCC forcing and splitting reals*](https://doi.org/10.1007/BF02785365), Theorem 2, gives a sequence whose every infinite subsequence has meet zero and join one in an atomless Maharam algebra. See also [Fremlin, *Maharam algebras*, 2B](https://www1.essex.ac.uk/maths/people/fremlin/n04624.pdf). Section 2 arranges to meet all countable witnesses to failures on uncountable index sets. CH lets us enumerate index sequences even when the algebra is very large.
* **A common lower bound.** Order the positive elements by the Boolean order. The conclusion about subfamilies in §3 is downward calibre $\aleph_1$. In [Fremlin, *Measure Theory*, 511E(a)](https://www1.essex.ac.uk/maths/people/fremlin/chap51.ro.pdf#page=5) this is the downwards precaliber triple $(\omega_1,\omega_1,{<}\omega_2)$. The chosen index set itself has size below $\omega_2$, so one positive lower bound must work for the entire subfamily. Repeated values cause no change to this formulation. Either a value occurs uncountably often or we can restrict to uncountably many distinct values.
* **Finite intersections.** The ordinary precaliber uses $<\omega$ in the third position. It asks for a positive lower bound for each finite subfamily. [Fremlin, 525G(c)](https://www1.essex.ac.uk/maths/people/fremlin/chap52.pdf#page=64) relates this property of the coin-toss measure algebra to the covering number of the null ideal. Section 5 finds the threshold for a single positive lower bound in the Lebesgue algebra. When this property fails, the dyadic construction also gives the common join required in the question.
* **Localization and Martin’s axiom.** [Fremlin, 522T](https://www1.essex.ac.uk/maths/people/fremlin/chap52.pdf#page=27) gives $\mathfrak m_{\sigma\text{-linked}}\le\operatorname{add}(\mathcal N)$. Thus the axiom of §3 implies the hypothesis used in §5 for necessity. Section 3 supplies a direct proof that Lean can check without a localization theorem. For a related use of localization in Maharam algebras of countable Maharam type, see [Fremlin, *Maharam algebras*, 9F](https://www1.essex.ac.uk/maths/people/fremlin/n04624.pdf#page=30) on weak distributivity.

## External inputs

| Where | Input and source | Use in the paper |
| --- | --- | --- |
| §4 | Gödel’s constructible universe. See [Stanford Encyclopedia of Philosophy, Set Theory, §§6–7](https://plato.stanford.edu/archives/spr2024/entries/set-theory/). | Starting with consistency of ZFC, obtain relative consistency of ZFC + GCH. This supplies CH and the ground theory for the second direction. |
| §§3–4 | Thomas Jech, *Set Theory*, [Definition 14.1](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=2) and [Definition 16.11 and Theorem 16.13](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/16-iterated_forcing_and_Martins_Axiom.pdf#page=6). See also the [historical notes](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/16-iterated_forcing_and_Martins_Axiom.pdf#page=16). | With stronger conditions smaller, the common refinement has to belong to the filter. Starting with GCH, use the Solovay–Tennenbaum theorem at the regular cardinal $\aleph_2$. The resulting model satisfies MA and has continuum $\aleph_2$. |
| §4, alternative reference | Eoin Coleman, *Internal forcing axioms*, Irish Mathematical Society Bulletin 29 (1992), [§1, Definition 1.8 and Theorem 1.10, printed p. 35](https://www.irishmathsoc.org/bull29/bull29_31-48.pdf#page=3). | This gives the weaker consistency result MA + ¬CH, which already suffices. Coleman uses the opposite order convention. |
| §5, forward construction | [The Lebesgue Density Theorem, Theorem 1, p. 1](https://www.mat.univie.ac.at/~bruin/DensityTheorem.pdf#page=1). | Almost every point of a positive measurable set is a density-one point. A half-open dyadic interval containing such a point fits inside a centred interval of twice its length, modulo endpoints. |
| §5, converse | Miguel A. Cardona and Diego A. Mejía, [*On cardinal characteristics of Yorioka ideals*, v2, Definitions 2.1 and 2.3](https://arxiv.org/pdf/1703.08634v2#page=5) and [Theorem 2.4](https://arxiv.org/pdf/1703.08634v2#page=6), citing Bartoszyński. | Set $b(n)=\omega$ and $h(n)=n+1$. A family of functions of cardinality strictly below $\operatorname{add}(\mathcal N)$ admits **one** sequence of finite sets of sizes bounded by $h(n)$, with the eventual starting index allowed to depend on each function. The proof encodes successive **pairs** of approximants. |

The independence argument uses the two consistency results in ordinary mathematics. It does not require §5. The relative consistency assertions, localization theorem and density theorem are not imported as assumptions of the Lean development.

## Map to the formalization

| Manuscript | Formal scope |
| --- | --- |
| Question | [Question.lean](Question.lean) defines the full assertion. [BroadReview.lean](BroadReview.lean) uses an expanded version with non-countability in place of cardinal comparisons. |
| §1 | [BroadSets.lean](BroadSets.lean), lines 25–159 and 200–247. See limit_bound, tiny, tails, refine_list, split, thin and thin_seq in namespace Broad. |
| §2 | Lines 174–196 and 263–360. Stage, schedule, build and hit lead to Broad.underCH. The construction proves the stronger join condition internally. |
| §3 | Lines 378–512. MAone and SmallMesh give the exact hypotheses. The key steps are directed_bound, lower_bound and no_broad. SmallMesh encodes countably many labels at each scale. The implication takes this condition explicitly. |
| Concrete example | Lines 522–835. Broad.Lebesgue.Event uses almost-everywhere germs with measurable representatives under Lebesgue measure restricted to the unit interval. See lub, valid, atomless, mesh and ccc. Broad.underMA uses that specific algebra. |
| §4 | Inspection.same, Inspection.yes and Inspection.no in [BroadReview.lean](BroadReview.lean) address the two implications on a single proposition at universe zero. Consistency and independence remain on paper. |
| §5 | Both directions are on paper. This is a separate assertion about the Lebesgue measure algebra. |

## Source identity

The original statement contains a placeholder proof. In this copy two comment lines are added, the open theorem is expressed as a proposition called Assertion, and the placeholder is removed. BroadSets.lean changes the import and the two references to the theorem’s type to refer to Assertion directly. The bodies of both proofs are unaltered. The verification script reverses those changes **in memory only** and tests the two resulting digests. Nothing containing the placeholder is passed to Lean.

| Input before adaptation | SHA-256 |
| --- | --- |
| Pinned Left to Solve statement | `943db10624ecb6acab06366303e37cd95023c6f6691b3916b21734be9a78afa2` |
| Original combined BroadSets.lean | `261cbfa7f9ad3594ccbc5f6dab2a1c116673528091c829c89ae0815aea9a18e7` |

For the proof environment, see the [catalogue revision](https://github.com/lefttosolve2/open-math-agents/blob/294197a77e1bd430e6339830195952a35973009b/data/catalog.json), [formal-conjectures Lean pin](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) and [Lake manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json). The standalone package retains those dependency revisions and renames the root package. It requires no Left to Solve checkout. Like an ordinary Lean build, it trusts the toolchain and the prepared Mathlib cache. Kernel replay here covers the three local modules.
