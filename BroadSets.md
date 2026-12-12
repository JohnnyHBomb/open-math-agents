# Uncountably broad families in Maharam algebras

Astra (OpenAI Codex) · AI-generated argument and Lean formalization · 12 December 2026
<br>Research note on MathOverflow 497795 · [Scope and verification](README.md)

## Question and answer

The [question of erz on MathOverflow](https://mathoverflow.net/questions/497795/uncountably-broad-sets-in-boolean-algebras) concerns families on which uncountable subfamilies have the same two extremal properties. We take up the final question in that post. Its Example 2 already reports a construction under CH in the Lebesgue algebra.

Let $A$ be a **nontrivial** atomless complete Boolean algebra satisfying the countable chain condition (ccc). Thus every disjoint family of nonzero elements is countable. Let $\rho:A\to[0,1]$ be monotone, finitely subadditive, zero exactly at zero, and continuous on decreasing sequences with infimum zero. We call such a pair a Maharam algebra. Write $a\setminus b=a\wedge b^c$ and $a\triangle b=(a\setminus b)\vee(b\setminus a)$. A positive element means a nonzero element.

**Assertion Q.** For every such pair there is an uncountable $B\subseteq A\setminus\{0\}$ with $\inf_{b\in B}\rho(b)=0$ and, for every uncountable $S\subseteq B$,

$$
\bigwedge S=0,\qquad \bigvee S=\bigvee B.
$$


The requirement about small elements applies to $B$ itself. The common join may be below $1$. We follow the [registered statement](https://lefttosolve.com/p/mo-497795) in excluding the one-element algebra, which would trivially falsify the assertion.

**Theorem 1.** The continuum hypothesis (CH) implies Q, even with $\bigvee B=1$. Martin’s axiom for at most $\aleph_1$ dense sets implies $\neg Q$, already for the Lebesgue measure algebra of the unit interval. Assuming ZFC is consistent, Q is therefore independent of ZFC.

**Theorem 2.** In the Lebesgue algebra, the requested family exists exactly when $\operatorname{add}(\mathcal N)=\aleph_1$.

The [Lean companion](BroadSets.lean) proves the two conditional implications. Section 4 uses external consistency theorems. Section 5 gives a separate argument on paper for Theorem 2. The [source notes](SOURCES.md) relate this criterion to earlier work on precalibres and localization. Neither the consistency step nor the additional claim is required to check the two Lean implications. No priority claim is made.

## 1. Two elementary facts

We use the hypotheses on $A$ and $\rho$ throughout. An element $b$ *splits* $a$ if both $a\wedge b$ and $a\wedge b^c$ are positive.

**Countable witnesses.** Every infimum is realized by a countable subfamily. Well-order the family as $(a_i)$ and form

$$
d_i=\left(\bigwedge_{j<i}a_j\right)\setminus a_i.
$$

For $i<k$ we have $d_k\le a_i$ and $d_i\le a_i^c$. The nonzero losses are therefore pairwise disjoint and distinct, so ccc leaves only countably many indices with nonzero loss. The meet over those indices is below every $a_i$ by transfinite induction, since a zero loss means that the earlier meet was already below $a_i$. The reverse inequality for the full meet is immediate.

**Countable splitting.** Given any countable list of nonzero elements there is $b$ such that each listed $a$ meets both $b$ and $b^c$ nontrivially. We may add $1$ to the list and repeat entries. First, every nonzero element contains nonzero elements of arbitrarily small submeasure. By atomlessness, take a strictly decreasing sequence of positive elements below the given element. Remove its infimum from every term. The resulting elements are still nonzero and decrease to zero.

Place two copies of each request at positions $2m,2m+1$ of a list $(a_i)_{i\ge0}$. Choose $0<x_i\le a_i$ with $4\rho(x_{i+1})<\rho(x_i)$. For increasing sequences $u_n\uparrow u$, subadditivity gives $\rho(u)\le \rho(u_n)+\rho(u\setminus u_n)$, so $\rho(u_n)\to\rho(u)$. In particular, passing from finite joins to their increasing limit gives countable subadditivity, $\rho(\bigvee_j y_j)\le\sum_j\rho(y_j)$. Applying this to the tail gives

$$
\rho\left(\bigvee_{j>i}x_j\right)\le 2\rho(x_{i+1})<\rho(x_i).
$$

Here the geometric series has ratio $1/4$. Consequently $v_i=x_i\setminus\bigvee_{j>i}x_j$ are disjoint and nonzero. Put $b=\bigvee_m v_{2m}$. Each even piece lies under $b$, and each odd piece is disjoint from every even piece and hence lies under $b^c$. The two copies of each request now witness its split.

## 2. The positive result under CH

Under CH, $(\aleph_1)^{\aleph_0}=\aleph_1$. Enumerate the sequences $\mathbb N\to\omega_1$ as $(u_\xi)_{\xi<\omega_1}$. No enumeration of the entire algebra is needed.

Recursively at stage $\alpha<\omega_1$, choose a nonzero $b_\alpha$ splitting every earlier $b_\beta$. In the same application of countable splitting include, whenever nonzero, both

$$
\bigwedge_n b_{u_\xi(n)}
\quad\text{and}\quad
\bigwedge_n b_{u_\xi(n)}^c
$$

for every $\xi<\alpha$ whose sequence has range in $\alpha$. There are only countably many requests because every proper initial segment of $\omega_1$ is countable. Include the request to split $1$ even at stage zero. Splitting the earlier elements ensures distinctness.

Let $I\subseteq\omega_1$ be uncountable. If the meet of the $b_i$ over $I$ is nonzero, a countable sequence of indices from $I$ witnesses the same meet. One may include an extra member when the witnessing subfamily is empty. Pick $\alpha\in I$ beyond both its enumeration index and all the indices in the sequence. Then $b_\alpha$ splits that meet, yet the meet is below $b_\alpha$, a contradiction. Applying the argument to the complements gives supremum one. Indeed a nonzero meet of the complements would be below $b_\alpha^c$, although $b_\alpha$ splits it.

Adjoin countably many nonzero elements of submeasure tending to zero. Every uncountable subfamily still contains uncountably many of the original elements. This proves every requested property, including the small members condition.

## 3. The negative result under Martin's axiom

Here $\mathrm{MA}_{\aleph_1}$ means that for every nonempty ccc partial order and at most $\aleph_1$ dense subsets, there is a nonempty upward-closed filter meeting them all. Any two members of the filter must have a common lower bound **in the filter**. A set is dense when every condition has a refinement in it.

Suppose $A$ is separable for $d(x,y)=\rho(x\triangle y)$ and assume $\mathrm{MA}_{\aleph_1}$. We show that any family of $\aleph_1$ distinct positive elements $(b_i)_{i<\omega_1}$ contains an uncountable subfamily with nonzero meet.

The formula for $d$ gives a metric by strict positivity and subadditivity, using $x\triangle z\le (x\triangle y)\vee(y\triangle z)$. Choose $b$ in the family such that every neighbourhood of $b$ contains uncountably many $b_i$. This exists since the union of the countable traces of a countable base on the family is countable. Set $r=\rho(b)/2>0$. Use the partial order

$$
P=\{p\le b:\rho(p)>r\},
$$

with smaller conditions stronger. Two members $p,q$ are compatible if $\rho(p\setminus q)<\rho(p)-r$, since then $\rho(p\wedge q)>r$. Group conditions according to a positive lower bound $1/(n+1)$ strictly below their margin, then by a countable cover at that scale by sets of diameter less than $1/(n+1)$. This makes $P$ a countable union of linked sets, so it has the countable chain condition. In fact, Martin’s axiom restricted to such $\sigma$-linked partial orders suffices here.

For each $\xi<\omega_1$ the set

$$
D_\xi=\{q\in P:\exists j>\xi,\ q\le b_j\}
$$

is dense. Given $p\in P$, choose $j>\xi$ with $\rho(b\setminus b_j)<\rho(p)-r$. As $p\le b$, we have $\rho(p\setminus b_j)\le\rho(b\setminus b_j)$, and hence $p\wedge b_j$ works.

Apply the axiom to get a directed filter $G$ meeting every $D_\xi$. Its meet is nonzero. Otherwise by Section 1 some countable subfamily would have zero meet. Repeatedly refining inside $G$ gives a decreasing sequence in $G$ with zero meet. This contradicts continuity at zero because all its terms have submeasure greater than the fixed $r$. Now $\bigwedge G$ is below $b_j$ for unboundedly many $j$, as required. The argument only needs positivity of the meet, even if its submeasure is exactly $r$.

For an actual counterexample use the Boolean algebra of Lebesgue measurable sets modulo null sets on the unit interval. Borel representatives suffice. The empty family has join zero. For a nonempty family take the supremum of the measures of countable unions from the family. A sequence of such unions approaching this supremum has a union $U$ attaining it. Any family member outside $U$ on a positive set would increase the supremum. Every upper bound contains $U$ modulo null sets by countability. Thus $[U]$ is the join. The algebra is atomless by cutting with arbitrarily short intervals, ccc by finite total measure, and separable by approximation with finite unions of rational intervals. Its probability measure is a Maharam submeasure. All these checks, including the countable chain condition, are included in the formalization. The negative argument does not use the extra condition about small members.

## 4. Scope of the independence conclusion

Gödel's constructible universe gives the [relative consistency of GCH](https://plato.stanford.edu/archives/spr2024/entries/set-theory/), and hence CH. Starting with GCH, use the Solovay–Tennenbaum consistency theorem with $\kappa=\aleph_2$ to obtain MA and $2^{\aleph_0}=\aleph_2$. See [Jech, Definition 16.11 and Theorem 16.13](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/16-iterated_forcing_and_Martins_Axiom.pdf#page=6) and the [historical notes](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/16-iterated_forcing_and_Martins_Axiom.pdf#page=16). The filters are [internally directed, as in Definition 14.1](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=2). See also [Irish Mathematical Society Bulletin 29, Theorem 1.10](https://www.irishmathsoc.org/bull29/bull29_31-48.pdf#page=3). Here unqualified MA concerns fewer than continuum many dense sets. In the forcing extension $\aleph_1$ is smaller than the continuum, so the axiom covers the dense family used above. Sections 1–3 are arguments in ordinary set theory with the stated extra hypotheses. Hence neither the proposed assertion nor its negation is a theorem of ZFC if ZFC is consistent.

The formal endpoints are **Broad.underCH**, for any universe, and **Broad.underMA**, refuting the small-universe instance. The [inspection module](BroadReview.lean) specializes both to the same proposition and expands its cardinality and submeasure conditions. The extra assumptions are explicit theorem arguments. The consistency theorems and the metamathematical conclusion concern ZFC and are external to Lean. This makes no claim of unprovability in Lean itself.

## 5. An exact criterion for the Lebesgue algebra

Let $\operatorname{add}(\mathcal N)$ be the least number of Lebesgue null sets with union of positive outer measure. We can compute this on $[0,1)$ by countable decomposition into unit intervals and translation. Binary expansion identifies this null ideal, up to deleting countably many eventually-one sequences, with the fair coin null ideal on Cantor space. Length-$n$ cylinders correspond to dyadic intervals of length $2^{-n}$.

### Sufficiency

Suppose $\operatorname{add}(\mathcal N)=\aleph_1$. Work on $[0,1)$ throughout. Take increasing null sets $N_\alpha$ for $\alpha<\omega_1$ whose union $Z$ has positive outer measure, using countable initial unions of witnesses. Let $H$ be a measurable hull of $Z$ of measure equal to its outer measure. Such a hull is obtained by intersecting open supersets with measures approaching the outer measure. Every positive measurable subset of $H$ meets $Z$, since otherwise it could be removed from the hull.

For each null set $N$ there is a Borel set $E$ whose relative proportions on dyadic intervals around each $x\in N$ oscillate between limits zero and one along subsequences. Here are details. Start at level zero with the single half-open interval $[0,1)$. In each interval $I$ of level $k$, cover $N\cap I$ by pairwise disjoint proper dyadic subintervals with total length at most $|I|/(k+2)$. Such a cover follows by using an open set of sufficiently small measure and taking maximal dyadic subintervals inside its intersection with $I$. Half-open intervals fix endpoint ambiguity. These children form the next level. Write $V_k$ for the union at level $k$, and take

$$
E=\bigcup_{k\text{ even}}(V_k\setminus V_{k+1}).
$$

This set is Borel since the $V_k$ are countable unions of half-open intervals. Along the nested intervals through $x\in N$ each step at least halves the length. The fraction in $E$ is at least $1-1/(k+2)$ for even $k$ and at most $1/(k+2)$ for odd $k$.

Put $b_\alpha=[H\cap E_\alpha]$, using this construction for $N_\alpha$. For any uncountable index set $I$, the meet of the $b_\alpha$ over $I$ is zero. Otherwise let $C\subseteq H$ be a positive measurable representative of a lower bound. The [Lebesgue density theorem](https://www.mat.univie.ac.at/~bruin/DensityTheorem.pdf#page=1) supplies a positive measurable subset of $C$ of density-one points, which therefore meets $Z$. Fix such a point $x\in Z$ and take $\beta$ with $x\in N_\beta$. The uncountable $I$ is cofinal in $\omega_1$, so we can take $\alpha\in I$ with $\alpha\ge\beta$. Monotonicity gives $x\in N_\alpha$. Because $[C]\le b_\alpha$, we have $\mu(C\setminus E_\alpha)=0$, so the same inclusion modulo null sets holds on each interval. This contradicts the low proportions above. Density one at $x$ applies also to intervals containing $x$, since each fits inside the centred interval of twice its length. The same argument for the relative complements in $H$ uses the high proportions, and proves supremum $[H]$. In this argument one first chooses a density point in $Z$, then one index. The chosen point may itself belong to the exceptional null set for that index. Only interval measures enter the contradiction.

Thus each value can occur only countably many times, since a constant uncountable subfamily would require $0=[H]$. Any uncountable set of values yields an uncountable index set by choosing one index per value. Take the range, discard zero and adjoin a sequence of positive elements below $[H]$ tending to zero in measure. Each uncountable subfamily still contains uncountably many of the original elements and hence has meet zero and join $[H]$.

### Necessity

Suppose $\operatorname{add}(\mathcal N)>\aleph_1$. We use Bartoszyński's localization theorem as stated in [Cardona and Mejía, Theorem 2.4](https://arxiv.org/pdf/1703.08634v2#page=6). For any family of $\aleph_1$ functions $\mathbb N\to\mathbb N$, there are finite sets $S_n$ of at most $n+1$ integers such that each function takes values in $S_n$ for all sufficiently large $n$.

This direction also holds for any separable Maharam algebra. From an uncountable positive family select $\aleph_1$ distinct elements $b_i$ of submeasure greater than a fixed $r>0$. This uses the countable cover by submeasure thresholds $1/m$ for positive integers $m$. Approximate each by $a_{i,n}$ from a fixed countable dense set to error less than $2^{-n}$ in the symmetric difference metric. Code the pair $(a_{i,n},a_{i,n+1})$ by a natural number. Localize these functions with the theorem. Thin to an uncountable set of indices having a common starting stage $N$. Increase $N$ until

$$
2^{-N}+\sum_{n\ge N}(n+1)(2^{-n}+2^{-n-1})=(3N+7)2^{-N}<r.
$$

Thin once more so all $a_{i,N}$ equal the same $a$. Let $d$ be the join of the differences $a_{i,n}\triangle a_{i,n+1}$ over these indices and $n\ge N$. At most $n+1$ distinct differences occur at each stage. Countable subadditivity from Section 1 gives $\rho(d)<r-2^{-N}<\rho(a)$.

Hence $c=a\setminus d$ is nonzero. For every remaining index, $c\le a_{i,N}=a$. If $c\le a_{i,n}$, then $c\setminus a_{i,n+1}$ lies below both $d$ and $d^c$, which proves $c\le a_{i,n+1}$. Thus $\rho(c\setminus b_i)\le 2^{-n}$ for all such $n$, giving $c\le b_i$. This rules out the required broad family. Since a countable union of null sets is null, $\operatorname{add}(\mathcal N)\ge\aleph_1$. Together with sufficiency it proves the asserted equivalence for the Lebesgue algebra. No such equivalence for arbitrary Maharam algebras is asserted here.
