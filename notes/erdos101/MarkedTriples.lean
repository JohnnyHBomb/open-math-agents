import Mathlib
import FormalConjecturesForMathlib.Geometry.«2d»

namespace MarkedTriples

open Finset Polynomial
open scoped Classical

/-- At most m roots are available on a red row. With m distinct marked slopes,
every root of its nonzero blue product is marked. -/
private theorem mem_full_row {P : ℝ[X]} {marks : Finset ℝ} (hne : P ≠ 0)
    (hd : P.natDegree ≤ marks.card) (hm : ∀ t ∈ marks, P.eval t = 0)
    {t : ℝ} (ht : P.eval t = 0) : t ∈ marks := by
  have h := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hm hd hne
  have ht' := (Polynomial.mem_roots hne).mpr ht
  rwa [h] at ht'

private theorem agree_at_extra {P Q : ℝ[X]} {m : ℕ} {M : Finset ℝ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m) (hM : M.card = m)
    (hmark : ∀ x ∈ M, P.eval x = 0 ∧ Q.eval x = 0)
    (k t : ℝ) (ht : t ∉ M) (hkt : Q.eval t = k * P.eval t) :
    Q = C k * P := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert t M)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa using hkt
    · simp [hmark x hx]
  · rw [Finset.card_insert_of_notMem ht, hM]
    exact Nat.lt_succ_of_le (max_le hQ ((Polynomial.natDegree_C_mul_le k P).trans hP))

/-- A color class in the dual affine chart consists of graphs y=f(x), where
each f is linear. Its arrangement polynomial is the product of y-f(x). -/
noncomputable def arrangement (S : Finset ℝ[X]) : Polynomial ℝ[X] :=
  ∏ r ∈ S, (X - C r)

private theorem arrangement_eval (S : Finset ℝ[X]) (r : ℝ[X]) :
    (arrangement S).eval r = ∏ a ∈ S, (r - a) := by
  simp [arrangement, Polynomial.eval_prod]

private theorem eval_row (S : Finset ℝ[X]) (r : ℝ[X]) (x : ℝ) :
    ((arrangement S).eval r).eval x = ∏ a ∈ S, (r.eval x - a.eval x) := by
  simp [arrangement_eval, Polynomial.eval_prod]

private theorem row_natDegree (S : Finset ℝ[X]) (r : ℝ[X]) (hr : r.natDegree ≤ 1)
    (hs : ∀ s ∈ S, s.natDegree ≤ 1) :
    ((arrangement S).eval r).natDegree ≤ S.card := by
  rw [arrangement_eval]
  calc
    _ ≤ ∑ a ∈ S, (r - a).natDegree := Polynomial.natDegree_prod_le ..
    _ ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum fun a ha =>
      (Polynomial.natDegree_sub_le ..).trans (max_le hr (hs a ha))
    _ = _ := by simp

private theorem arrangement_deg (S : Finset ℝ[X]) : (arrangement S).natDegree = S.card :=
  Polynomial.natDegree_finsetProd_X_sub_C_eq_card S id

private theorem arrangement_top (S : Finset ℝ[X]) : (arrangement S).coeff S.card = 1 := by
  rw [← arrangement_deg S]
  exact Polynomial.monic_prod_X_sub_C id S

private theorem pencil_identity {R B G : Finset ℝ[X]} {m : ℕ}
    (hr : R.card = m) (hb : B.card = m) (hg : G.card = m) {k : ℝ}
    (hrow : ∀ r ∈ R, (arrangement G).eval r = C k * (arrangement B).eval r) :
    arrangement G = C (C k) * arrangement B + C (1 - C k) * arrangement R := by
  let D := arrangement G - C (C k) * arrangement B - C (1 - C k) * arrangement R
  have hzero (r) (hir : r ∈ R) : (arrangement R).eval r = 0 := by
    rw [arrangement_eval]
    exact Finset.prod_eq_zero hir (sub_self r)
  have root (r) (hir : r ∈ R) : D.eval r = 0 := by simp [D, hzero r hir, hrow r hir]
  have degree : D.natDegree ≤ m := by
    apply (Polynomial.natDegree_sub_le ..).trans
    apply max_le
    · apply (Polynomial.natDegree_sub_le ..).trans
      exact max_le ((arrangement_deg G).trans hg).le
        ((Polynomial.natDegree_C_mul_le _ _).trans ((arrangement_deg B).trans hb).le)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((arrangement_deg R).trans hr).le
  have coeff0 : D.coeff m = 0 := by
    have tr := arrangement_top R
    have tb := arrangement_top B
    have tg := arrangement_top G
    simp only [hr] at tr
    simp only [hb] at tb
    simp only [hg] at tg
    simp only [D, coeff_sub, coeff_C_mul, tr, tb, tg, mul_one, sub_self]
  have hD : D = 0 := by
    by_contra ne
    have strict : D.natDegree < R.card := by
      rw [hr]
      refine lt_of_le_of_ne degree ?_
      intro he
      apply Polynomial.leadingCoeff_ne_zero.mpr ne
      rw [← Polynomial.coeff_natDegree, he, coeff0]
    exact ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ R root strict)
  change arrangement G - C (C k) * arrangement B - C (1 - C k) * arrangement R = 0 at hD
  linear_combination hD

private theorem divides_of_full_rows (F : Finset ℝ[X]) (D : Polynomial ℝ[X])
    (on_rows : ∀ i ∈ F, D.eval i = 0) : arrangement F ∣ D := by
  by_cases hz : D = 0
  · simp [hz]
  change (F.val.map (fun i => X - C i)).prod ∣ D
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hz _).mpr
  exact Finset.val_le_iff_val_subset.mpr fun i hi => (D.mem_roots hz).mpr (on_rows i hi)

/-- At most m-2 missing marks force equal-sized red, blue and green dual
arrangements into one polynomial pencil. The incidences need not form a
reduced complete intersection. -/
theorem arrangement_pencil {R B G : Finset ℝ[X]} (marks : ℝ[X] → Finset ℝ)
    (cross : ℝ[X] → ℝ[X] → ℝ) {m h : ℕ}
    (hr : R.card = m) (hb : B.card = m) (hg : G.card = m)
    (disj : Disjoint R B)
    (lin : ∀ p ∈ R ∪ B ∪ G, p.natDegree ≤ 1)
    (meet : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → i.eval (cross i j) = j.eval (cross i j))
    (unique : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → cross i j ∈ marks i → cross i j ∉ marks j)
    (marked : ∀ i ∈ R, ∀ t ∈ marks i, (∃ b ∈ B, i.eval t = b.eval t) ∧
      (∃ g ∈ G, i.eval t = g.eval t))
    (cost : ∑ i ∈ R, (m - (marks i).card) ≤ h) (small : h + 1 < m) :
    ∃ k : ℝ, arrangement G = C (C k) * arrangement B + C (1 - C k) * arrangement R := by
  classical
  have rlin i (hi : i ∈ R) := lin i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  have blin i (hi : i ∈ B) := lin i (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have glin i (hi : i ∈ G) := lin i (Finset.mem_union_right _ hi)
  have bfac i (hi : i ∈ R) : (arrangement B).eval i ≠ 0 := by
    rw [arrangement_eval]
    apply Finset.prod_ne_zero_iff.mpr
    exact fun b h => sub_ne_zero.mpr (fun he => Finset.disjoint_left.mp disj hi (he ▸ h))
  have eval0 (S : Finset ℝ[X]) (i : ℝ[X]) t (hit : ∃ s ∈ S, i.eval t = s.eval t) :
      ((arrangement S).eval i).eval t = 0 := by
    rw [eval_row]
    obtain ⟨s,hs,e⟩ := hit
    exact Finset.prod_eq_zero hs (sub_eq_zero.mpr e)
  let P := fun i => (arrangement B).eval i
  let Q := fun i => (arrangement G).eval i
  have bp i (hi : i ∈ R) : (P i).natDegree ≤ m := (row_natDegree B i (rlin i hi) blin).trans_eq hb
  have gp i (hi : i ∈ R) : (Q i).natDegree ≤ m := (row_natDegree G i (rlin i hi) glin).trans_eq hg
  have hm i (hi : i ∈ R) t (ht : t ∈ marks i) : (P i).eval t = 0 ∧ (Q i).eval t = 0 :=
    ⟨eval0 B i t (marked i hi t ht).1, eval0 G i t (marked i hi t ht).2⟩
  have hsize i (hi : i ∈ R) : (marks i).card ≤ m := by
    by_contra! h
    exact bfac i hi (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _
      (fun t ht => (hm i hi t ht).1) ((bp i hi).trans_lt h))
  let F := R.filter (fun i => (marks i).card = m)
  have subF : F ⊆ R := Finset.filter_subset _ _
  have sizeF {i} (hi : i ∈ F) : (marks i).card = m := (Finset.mem_filter.mp hi).2
  let miss := fun i => m - (marks i).card
  have posmiss {i} (hi : i ∈ R \ F) : 1 ≤ miss i := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hi
    have hn : (marks i).card ≠ m := fun h => hout (Finset.mem_filter.mpr ⟨hin,h⟩)
    dsimp [miss]
    have := hsize i hin
    omega
  have upper (S : Finset ℝ[X]) (hs : S ⊆ R \ F) : S.card ≤ ∑ j ∈ S, miss j := by
    simpa using (Finset.sum_le_sum (f := fun _ => 1) (g := miss) (s := S) (fun j hj => posmiss (hs hj)))
  have nF : (R \ F).card ≤ h := (upper _ (fun _ h => h)).trans <|
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans cost
  have cards := Finset.card_sdiff_add_card_eq_card subF
  obtain ⟨r, hrF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have hrR := subF hrF
  have exists_t : ∃ t : ℝ, (P r).eval t ≠ 0 := by
    by_contra! hn
    exact bfac r hrR (Polynomial.funext (by simpa using hn))
  obtain ⟨t0, ht0⟩ := exists_t
  let k := (Q r).eval t0 / (P r).eval t0
  have hr0 : Q r = C k * P r := agree_at_extra (bp r hrR) (gp r hrR) (sizeF hrF)
    (hm r hrR) k t0 (fun ht => ht0 (hm r hrR t0 ht).1) (by dsimp [k]; field_simp)
  have same (S : Finset ℝ[X]) {i j} (hi : i ∈ R) (hj : j ∈ R) (hne : i ≠ j) :
      ((arrangement S).eval i).eval (cross i j) = ((arrangement S).eval j).eval (cross i j) := by
    simp only [eval_row, meet i hi j hj hne]
  have fresh {i j} (hi : i ∈ R) (hj : j ∈ F) (hne : i ≠ j) : cross i j ∉ marks i := by
    intro hx
    apply unique i hi j (subF hj) hne hx
    apply mem_full_row (bfac j (subF hj)) ((bp j (subF hj)).trans_eq (sizeF hj).symm)
      (fun t ht => (hm j (subF hj) t ht).1)
    rw [← same B hi (subF hj) hne]
    exact (hm i hi _ hx).1
  have fullRows {i} (hi : i ∈ F) : Q i = C k * P i := by
    by_cases ne : i = r
    · simpa [ne] using hr0
    apply agree_at_extra (bp i (subF hi)) (gp i (subF hi)) (sizeF hi) (hm i (subF hi))
      k (cross i r) (fresh (subF hi) hrF ne)
    change ((arrangement G).eval i).eval _ = k * ((arrangement B).eval i).eval _
    rw [same G (subF hi) hrR ne, same B (subF hi) hrR ne]
    change (Q r).eval _ = k * (P r).eval _
    simp [hr0]
  let D := arrangement G - C (C k) * arrangement B
  have hD i : D.eval i = Q i - C k * P i := by simp [D, Q, P]
  obtain ⟨E, factor⟩ := divides_of_full_rows F D (fun j hj => by rw [hD, fullRows hj, sub_self])
  refine ⟨k, pencil_identity hr hb hg (fun i hi => ?_)⟩
  by_cases inF : i ∈ F
  · exact fullRows inF
  have missing : miss i < F.card := by
    have his : i ∈ R \ F := Finset.mem_sdiff.mpr ⟨hi,inF⟩
    have ev := upper ((R \ F).erase i) (Finset.erase_subset ..)
    have bound : (∑ j ∈ R \ F, miss j) ≤ h := (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans cost
    have sv := Finset.sum_erase_add (R \ F) miss his
    rw [Finset.card_erase_of_mem his] at ev
    omega
  have distinct {j} (hj : j ∈ F) : i ≠ j := fun he => inF (he ▸ hj)
  have deg_one {j} (hj : j ∈ F) : (i-j).natDegree = 1 := by
    have le := (Polynomial.natDegree_sub_le ..).trans (max_le (rlin i hi) (rlin j (subF hj)))
    by_contra! hn
    have eq := Polynomial.eq_C_of_natDegree_eq_zero (show (i-j).natDegree = 0 by omega)
    have az : (i-j).eval (cross i j) = 0 := by simp [meet i hi j (subF hj) (distinct hj)]
    rw [eq, eval_C] at az
    exact sub_ne_zero.mpr (distinct hj) (by rw [eq, az, C_0])
  have degF : ((arrangement F).eval i).natDegree = F.card := by
    rw [arrangement_eval, Polynomial.natDegree_prod F (fun j => i - j) (fun j hj => sub_ne_zero.mpr (distinct hj))]
    simp [Finset.sum_congr rfl (fun j hj => deg_one hj)]
  have hmon {t} (ht : t ∈ marks i) : ((arrangement F).eval i).eval t ≠ 0 := by
    rw [eval_row]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj he
    have zx : (i-j).eval (cross i j) = 0 := by simp [meet i hi j (subF hj) (distinct hj)]
    have ht' : t ∈ ({cross i j} : Finset ℝ) := mem_full_row (sub_ne_zero.mpr (distinct hj))
      (by simp [deg_one hj]) (by simpa using zx) (by simpa using he)
    exact fresh hi hj (distinct hj) (Finset.mem_singleton.mp ht' ▸ ht)
  have di := congrArg (fun f : Polynomial ℝ[X] => f.eval i) factor
  change D.eval i = (arrangement F * E).eval i at di
  rw [Polynomial.eval_mul] at di
  suffices zero : D.eval i = 0 by exact sub_eq_zero.mp ((hD i).symm.trans zero)
  by_contra hz
  have hneF : (arrangement F).eval i ≠ 0 := fun he => hz (by rw [di, he, zero_mul])
  have neE : E.eval i ≠ 0 := fun he => hz (by rw [di, he, mul_zero])
  have bd : (D.eval i).natDegree ≤ m := by
    rw [hD]
    exact (Polynomial.natDegree_sub_le ..).trans <| max_le (gp i hi)
      ((Polynomial.natDegree_C_mul_le k _).trans (bp i hi))
  rw [di, Polynomial.natDegree_mul hneF neE, degF] at bd
  apply neE
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (marks i)
  · intro t ht
    have hroot : (D.eval i).eval t = 0 := by simp [hD, (hm i hi t ht).1, (hm i hi t ht).2]
    rw [di, eval_mul, mul_eq_zero] at hroot
    exact hroot.resolve_left (hmon ht)
  · dsimp [miss] at missing
    omega

open EuclideanGeometry
open scoped EuclideanGeometry

/-- The original point (u,v) corresponds to the dual graph y = u*x + v. -/
noncomputable def dual (p : ℝ²) : ℝ[X] := C (p 0) * X + C (p 1)

private theorem dual_eval (p : ℝ²) (t : ℝ) : (dual p).eval t = p 0 * t + p 1 := by
  simp [dual]

private theorem dual_inj : Function.Injective dual := by
  intro p q h
  have h1 := congrArg (fun f : ℝ[X] => f.coeff 1) h
  have h0 := congrArg (fun f : ℝ[X] => f.coeff 0) h
  ext i
  fin_cases i
  · simpa [dual, coeff_C_mul_X] using h1
  · simpa [dual, coeff_C_mul_X] using h0

private theorem dual_deg (p : ℝ²) : (dual p).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

noncomputable def crossing (f g : ℝ[X]) : ℝ := (g.coeff 0 - f.coeff 0) / (f.coeff 1 - g.coeff 1)

private theorem cross_formula (p q : ℝ²) : crossing (dual p) (dual q) =
    (q 1 - p 1) / (p 0 - q 0) := by simp [crossing, dual]

private theorem cross_eval {p q : ℝ²} (h : p 0 ≠ q 0) :
    (dual p).eval (crossing (dual p) (dual q)) = (dual q).eval (crossing (dual p) (dual q)) := by
  rw [cross_formula, dual_eval, dual_eval]
  field_simp [sub_ne_zero.mpr h]
  ring

private theorem line_chart {p q : ℝ²} (hne : p 0 ≠ q 0) {t : ℝ}
    (ht : (dual p).eval t = (dual q).eval t) :
    (line[ℝ, p, q] : Set ℝ²) = {a | (dual a).eval t = (dual p).eval t} := by
  simp only [dual_eval] at ht ⊢
  ext a
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w,rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination -w * ht
  · intro ha
    refine ⟨(a 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · change (a 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = a 0
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
      ring
    · change (a 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = a 1
      field_simp [sub_ne_zero.mpr hne.symm]
      linear_combination (p 0-a 0) * ht + (p 0-q 0) * ha

/-- Near saturation of the original tripartite marked-line problem forces a
pencil identity. Here the axes have been chosen so that the first coordinates
of the points are pairwise distinct. The argument allows coincident intersections of the red and blue arrangements. -/
theorem marked_triples_pencil {W₁ W₂ W₃ : Finset ℝ²} {m h : ℕ}
    (w₁ : W₁.card = m) (w₂ : W₂.card = m) (w₃ : W₃.card = m)
    (sep : Disjoint W₁ W₂)
    (chart : (↑(W₁ ∪ W₂ ∪ W₃) : Set ℝ²).InjOn (fun p => p 0))
    (T : Finset (ℝ² × ℝ² × ℝ²))
    (ht : ∀ e ∈ T, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hi : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (many : m ^ 2 ≤ T.card + h) (few : h + 1 < m) :
    ∃ k : ℝ, arrangement (W₃.image dual) =
      C (C k) * arrangement (W₂.image dual) + C (1 - C k) * arrangement (W₁.image dual) := by
  classical
  let R := W₁.image dual
  let B := W₂.image dual
  let G := W₃.image dual
  let x := fun e : ℝ² × ℝ² × ℝ² => crossing (dual e.1) (dual e.2.1)
  let fiber := fun i : ℝ[X] => T.filter (fun e => dual e.1 = i)
  let marks := fun i => (fiber i).image x
  have hr : R.card = m := (Finset.card_image_of_injective _ dual_inj).trans w₁
  have hb : B.card = m := (Finset.card_image_of_injective _ dual_inj).trans w₂
  have hg : G.card = m := (Finset.card_image_of_injective _ dual_inj).trans w₃
  have subR : W₁ ⊆ W₁ ∪ W₂ ∪ W₃ := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have subB : W₂ ⊆ W₁ ∪ W₂ ∪ W₃ := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have separated : Disjoint R B := Finset.disjoint_left.mpr (by
    rintro f hf hg
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hg
    exact Finset.disjoint_left.mp sep hi' ((dual_inj he) ▸ hj))
  have ne_coord (e) (he : e ∈ T) : e.1 0 ≠ e.2.1 0 := fun heq =>
    Finset.disjoint_left.mp sep (ht e he).1 <|
      (chart (subR (ht e he).1) (subB (ht e he).2.1) heq) ▸ (ht e he).2.1
  have chart_line (e) (he : e ∈ T) :
      (line[ℝ, e.1, e.2.1] : Set ℝ²) =
        {p | (dual p).eval (x e) = (dual e.1).eval (x e)} :=
    line_chart (ne_coord e he) (cross_eval (ne_coord e he))
  have site_inj (e) (he : e ∈ T) (f) (hf : f ∈ T) (hxe : x e = x f)
      (hy : (dual e.1).eval (x e) = (dual f.1).eval (x f)) : e = f := by
    apply hi he hf
    apply SetLike.ext'
    rw [chart_line e he, chart_line f hf, hy, hxe]
  have meet (i) (hir : i ∈ R) (j) (hjr : j ∈ R) (hne : i ≠ j) :
      i.eval (crossing i j) = j.eval (crossing i j) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hir
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hjr
    exact cross_eval (fun h => hne (congrArg dual (chart (subR hp) (subR hq) h)))
  have marks_witness (i) (t) (hm : t ∈ marks i) :
      ∃ e ∈ T, dual e.1 = i ∧ x e = t := by
    obtain ⟨e,he,xt⟩ := Finset.mem_image.mp hm
    obtain ⟨ein,ef⟩ := Finset.mem_filter.mp he
    exact ⟨e,ein,ef,xt⟩
  have unique (i) (hir : i ∈ R) (j) (hjr : j ∈ R) (ne : i ≠ j)
      (hmi : crossing i j ∈ marks i) (hmj : crossing i j ∈ marks j) : False := by
    obtain ⟨e, he, ei, ex⟩ := marks_witness _ _ hmi
    obtain ⟨f, hf, fj, fx⟩ := marks_witness _ _ hmj
    have hef := site_inj e he f hf (ex.trans fx.symm) (by rw [ei, fj, ex, fx]; exact meet i hir j hjr ne)
    exact ne (ei.symm.trans (hef ▸ fj))
  have marked (i) (_ : i ∈ R) (t) (htm : t ∈ marks i) :
      (∃ b ∈ B, i.eval t = b.eval t) ∧ (∃ g ∈ G, i.eval t = g.eval t) := by
    obtain ⟨e, he, rfl, rfl⟩ := marks_witness _ _ htm
    refine ⟨⟨dual e.2.1, Finset.mem_image_of_mem _ (ht e he).2.1, cross_eval (ne_coord e he)⟩,
      dual e.2.2, Finset.mem_image_of_mem _ (ht e he).2.2.1, ?_⟩
    have con : e.2.2 ∈ (line[ℝ,e.1,e.2.1] : Set ℝ²) := (ht e he).2.2.2
    rw [chart_line e he] at con
    exact con.symm
  have count (i) : (marks i).card = (fiber i).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf eq
    obtain ⟨ein,ei⟩ := Finset.mem_filter.mp he
    obtain ⟨fin,fi⟩ := Finset.mem_filter.mp hf
    exact site_inj e ein f fin eq (by rw [ei,fi,eq])
  have row_cap (i) (hir : i ∈ R) : (marks i).card ≤ m := by
    rw [count]
    let blue := fun e : ℝ² × ℝ² × ℝ² => e.2.1
    have inj : (fiber i : Set (ℝ² × ℝ² × ℝ²)).InjOn blue := by
      intro e he f hf heq
      obtain ⟨ein,ei⟩ := Finset.mem_filter.mp he
      obtain ⟨fin,fi⟩ := Finset.mem_filter.mp hf
      have re := dual_inj (ei.trans fi.symm)
      change e.2.1 = f.2.1 at heq
      exact hi ein fin (by change line[ℝ,e.1,e.2.1] = line[ℝ,f.1,f.2.1]; rw [re,heq])
    rw [← Finset.card_image_of_injOn inj, ← w₂]
    apply Finset.card_le_card
    intro b bh
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp bh
    exact (ht e (Finset.mem_filter.mp he).1).2.1
  have total : T.card = ∑ i ∈ R, (marks i).card := by
    simp only [count]
    exact Finset.card_eq_sum_card_fiberwise (f := fun e : ℝ² × ℝ² × ℝ² => dual e.1)
      (fun e he => Finset.mem_image_of_mem _ (ht e he).1)
  have cost : ∑ i ∈ R, (m - (marks i).card) ≤ h := by
    have eqn : (∑ i ∈ R, (m - (marks i).card)) + T.card = m ^ 2 := by
      rw [total, ← Finset.sum_add_distrib]
      calc
        _ = ∑ _i ∈ R, m := Finset.sum_congr rfl (fun i h => Nat.sub_add_cancel (row_cap i h))
        _ = _ := by simp [hr, sq]
    omega
  apply arrangement_pencil marks crossing hr hb hg separated _ meet unique marked cost few
  · intro f hf
    rcases Finset.mem_union.mp hf with h | h
    · rcases Finset.mem_union.mp h with h | h <;>
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h <;> exact dual_deg p
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact dual_deg p

private theorem row_ne_zero {S : Finset ℝ[X]} {i : ℝ[X]} (hi : i ∉ S) :
    (arrangement S).eval i ≠ 0 := by
  rw [arrangement_eval]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun e => hi (e ▸ hj))

/-- Intersecting a line arrangement with another line counts each coincident
intersection with its multiplicity. This detects even nonordinary basepoints. -/
private theorem crossing_count {S : Finset ℝ[X]} {r : ℝ[X]} (t : ℝ) (hr : r ∉ S)
    (rlin : r.natDegree ≤ 1) (slin : ∀ s ∈ S, s.natDegree ≤ 1) :
    rootMultiplicity t ((arrangement S).eval r) = (S.filter (fun s => s.eval t = r.eval t)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [arrangement]
  | @insert s S hs ih =>
    have hr' : r ∉ S := fun h => hr (Finset.mem_insert_of_mem h)
    have ne : r ≠ s := fun h => hr (h ▸ Finset.mem_insert_self ..)
    have bd := (Polynomial.natDegree_sub_le r s).trans (max_le rlin (slin s (Finset.mem_insert_self ..)))
    have mult : rootMultiplicity t (r-s) = if s.eval t = r.eval t then 1 else 0 := by
      by_cases h : s.eval t = r.eval t
      · have e := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (p := r-s) (S := {t})
          (by simpa using sub_eq_zero.mpr h.symm)
          (by simpa using bd) (sub_ne_zero.mpr ne)
        rw [← Polynomial.count_roots, e, if_pos h]
        simp
      · exact (Polynomial.rootMultiplicity_eq_zero (show ¬ IsRoot (r-s) t by
          simpa [IsRoot.def, sub_eq_zero] using Ne.symm h)).trans (if_neg h).symm
    rw [show arrangement (insert s S) = (X - C s) * arrangement S by
      simp [arrangement,hs], eval_mul, eval_sub, eval_X, eval_C,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (sub_ne_zero.mpr ne) (row_ne_zero hr')),
      mult, ih hr' (fun x hx => slin x (Finset.mem_insert_of_mem hx))]
    by_cases e : s.eval t = r.eval t <;> simp [Finset.filter_insert, hs, e, Nat.add_comm]

private theorem compare_rows {S₁ S₂ : Finset ℝ[X]} {r : ℝ[X]} (t : ℝ) (a : ℝ)
    (h₁ : r ∉ S₁) (h₂ : r ∉ S₂) (dr : r.natDegree ≤ 1)
    (d₁ : ∀ s ∈ S₁, s.natDegree ≤ 1) (d₂ : ∀ s ∈ S₂, s.natDegree ≤ 1)
    (eq : (arrangement S₁).eval r = C a * (arrangement S₂).eval r) :
    (S₁.filter (fun s => s.eval t = r.eval t)).card = (S₂.filter (fun s => s.eval t = r.eval t)).card := by
  rw [← crossing_count t h₁ dr d₁, ← crossing_count t h₂ dr d₂, eq,
    rootMultiplicity_mul (eq ▸ row_ne_zero h₁), rootMultiplicity_C, zero_add]

/-- At every common red and blue crossing in a three-color pencil, all colors
have the same positive multiplicity. -/
theorem equal_fibers {R B G : Finset ℝ[X]} (sepRB : Disjoint R B) (sepRG : Disjoint R G)
    (sepBG : Disjoint B G) (dlin : ∀ f ∈ R ∪ B ∪ G, f.natDegree ≤ 1)
    {k : ℝ} (pencil : arrangement G = C (C k) * arrangement B + C (1-C k) * arrangement R)
    {r b : ℝ[X]} (hr : r ∈ R) (hb : b ∈ B) (t : ℝ) (eq : r.eval t = b.eval t) :
    let hits := fun (S : Finset ℝ[X]) => (S.filter (fun s => s.eval t = r.eval t)).card
    hits R = hits B ∧ hits B = hits G := by
  have zero (S : Finset ℝ[X]) (p) (hp : p ∈ S) : (arrangement S).eval p = 0 := by
    rw [arrangement_eval]
    exact Finset.prod_eq_zero hp (sub_self p)
  have dR i (h : i ∈ R) := dlin i (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have dB i (h : i ∈ B) := dlin i (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have dG i (h : i ∈ G) := dlin i (Finset.mem_union_right _ h)
  have er := congrArg (fun A : Polynomial ℝ[X] => A.eval r) pencil
  simp only [eval_add, eval_mul, eval_C, zero R r hr, mul_zero, add_zero] at er
  have eb := congrArg (fun A : Polynomial ℝ[X] => A.eval b) pencil
  simp only [eval_add, eval_mul, eval_C, zero B b hb, mul_zero, zero_add] at eb
  have red := compare_rows t k (Finset.disjoint_left.mp sepRG hr) (Finset.disjoint_left.mp sepRB hr)
    (dR r hr) dG dB er
  have blue := compare_rows t (1-k) (Finset.disjoint_left.mp sepBG hb)
    (Finset.disjoint_left.mp sepRB.symm hb) (dB b hb) dG dR (by simpa only [map_sub, map_one] using eb)
  rw [← eq] at blue
  exact ⟨blue.symm.trans red, red.symm⟩

private theorem image_disjoint {A B : Finset ℝ²} (h : Disjoint A B) :
    Disjoint (A.image dual) (B.image dual) := by
  apply Finset.disjoint_left.mpr
  intro f ha hb
  obtain ⟨a, hain, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hbin, e⟩ := Finset.mem_image.mp hb
  exact Finset.disjoint_left.mp h hain ((dual_inj e) ▸ hbin)

private theorem line_count {p q : ℝ²} (t : ℝ) (hne : p 0 ≠ q 0)
    (eq : (dual p).eval t = (dual q).eval t) (S : Finset ℝ²) :
    ((S.image dual).filter (fun i => i.eval t = (dual p).eval t)).card =
      (S.filter (fun s => s ∈ line[ℝ,p,q])).card := by
  classical
  rw [← Finset.card_image_of_injective (S.filter (fun s => s ∈ line[ℝ,p,q])) dual_inj]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,eqv⟩
    exact ⟨s, ⟨hs, show s ∈ (line[ℝ,p,q] : Set ℝ²) by rw [line_chart hne eq]; exact eqv⟩, rfl⟩
  · rintro ⟨s,⟨hs,hl⟩,rfl⟩
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    change s ∈ (line[ℝ,p,q] : Set ℝ²) at hl
    rw [line_chart hne eq] at hl
    exact hl

private lemma at_most_four {W : Finset ℝ²} (no5 : NonCollinearFor 5 (W : Set ℝ²))
    (p q : ℝ²) : (W.filter (fun a => a ∈ line[ℝ,p,q])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hsub,hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (W.filter (fun a => a ∈ line[ℝ,p,q])).card by omega)
  apply no5 (U : Set ℝ²) (fun z hz => (Finset.mem_filter.mp (hsub hz)).1) U.finite_toSet
    (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, fun x hx => ?_⟩
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hsub hx)).2
  exact ⟨t, by simp [AffineMap.lineMap_apply]⟩

/-- Near-completion forces equal color multiplicities on every red-blue line. -/
theorem chart_balanced {W₁ W₂ W₃ : Finset ℝ²} {m h : ℕ}
    (w₁ : W₁.card = m) (w₂ : W₂.card = m) (w₃ : W₃.card = m)
    (rb : Disjoint W₁ W₂) (rg : Disjoint W₁ W₃) (bg : Disjoint W₂ W₃)
    (chart : (↑(W₁ ∪ W₂ ∪ W₃) : Set ℝ²).InjOn (fun p => p 0))
    (T : Finset (ℝ² × ℝ² × ℝ²))
    (ht : ∀ e ∈ T, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hi : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (many : m ^ 2 ≤ T.card + h) (few : h + 1 < m) :
    ∀ p ∈ W₁, ∀ q ∈ W₂, let pred := fun s => s ∈ line[ℝ,p,q]
      (W₁.filter pred).card = (W₂.filter pred).card ∧ (W₂.filter pred).card = (W₃.filter pred).card := by
  classical
  obtain ⟨k, hk⟩ := marked_triples_pencil w₁ w₂ w₃ rb chart T ht hi many few
  intro p hp q hq
  let pred := fun s => s ∈ line[ℝ,p,q]
  let t := crossing (dual p) (dual q)
  have ne : p 0 ≠ q 0 := by
    intro he
    have eq := chart (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      (Finset.mem_union_left _ (Finset.mem_union_right _ hq)) he
    exact Finset.disjoint_left.mp rb hp (eq ▸ hq)
  have coord := cross_eval ne
  have dlin : ∀ f ∈ W₁.image dual ∪ W₂.image dual ∪ W₃.image dual, f.natDegree ≤ 1 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h | h
    · rcases Finset.mem_union.mp h with h | h <;>
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h <;> exact dual_deg a
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact dual_deg a
  obtain ⟨eqRB,eqBG⟩ := equal_fibers (image_disjoint rb) (image_disjoint rg) (image_disjoint bg)
    dlin hk (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq) t coord
  dsimp only at eqRB eqBG
  rw [line_count t ne coord W₁, line_count t ne coord W₂] at eqRB
  rw [line_count t ne coord W₂, line_count t ne coord W₃] at eqBG
  exact ⟨eqRB,eqBG⟩

theorem simple_of_no_five {W₁ W₂ W₃ : Finset ℝ²} {p q : ℝ²} (hp : p ∈ W₁)
    (rb : Disjoint W₁ W₂) (rg : Disjoint W₁ W₃) (bg : Disjoint W₂ W₃)
    (no5 : NonCollinearFor 5 ((W₁ ∪ W₂ ∪ W₃ : Finset ℝ²) : Set ℝ²))
    (balanced : let pred := fun s => s ∈ line[ℝ,p,q];
      (W₁.filter pred).card = (W₂.filter pred).card ∧ (W₂.filter pred).card = (W₃.filter pred).card) :
    let pred := fun s => s ∈ line[ℝ,p,q];
      (W₁.filter pred).card = 1 ∧ (W₂.filter pred).card = 1 ∧ (W₃.filter pred).card = 1 := by
  classical
  let pred := fun s => s ∈ line[ℝ,p,q]
  obtain ⟨eqRB,eqBG⟩ := balanced
  have pos : 0 < (W₁.filter pred).card := Finset.card_pos.mpr
    ⟨p, Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ..⟩⟩
  have cap := at_most_four no5 p q
  change ((W₁ ∪ W₂ ∪ W₃).filter pred).card ≤ 4 at cap
  rw [Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨rg.mono (Finset.filter_subset ..) (Finset.filter_subset ..),
      bg.mono (Finset.filter_subset ..) (Finset.filter_subset ..)⟩),
    Finset.card_union_of_disjoint (rb.mono (Finset.filter_subset ..) (Finset.filter_subset ..))] at cap
  change (W₁.filter pred).card = (W₂.filter pred).card at eqRB
  change (W₂.filter pred).card = (W₃.filter pred).card at eqBG
  change (W₁.filter pred).card + (W₂.filter pred).card + (W₃.filter pred).card ≤ 4 at cap
  change (W₁.filter pred).card = 1 ∧ (W₂.filter pred).card = 1 ∧ (W₃.filter pred).card = 1
  omega

/-- A partial three-colored configuration missing at most m-2 of its m²
possible marked carriers completes on the original point sets: every red-blue
line has exactly one point of each color. -/
theorem every_red_blue_pair_completes {W₁ W₂ W₃ : Finset ℝ²} {m h : ℕ}
    (w₁ : W₁.card = m) (w₂ : W₂.card = m) (w₃ : W₃.card = m)
    (rb : Disjoint W₁ W₂) (rg : Disjoint W₁ W₃) (bg : Disjoint W₂ W₃)
    (chart : (↑(W₁ ∪ W₂ ∪ W₃) : Set ℝ²).InjOn (fun p => p 0))
    (no5 : NonCollinearFor 5 ((W₁ ∪ W₂ ∪ W₃ : Finset ℝ²) : Set ℝ²))
    (T : Finset (ℝ² × ℝ² × ℝ²))
    (ht : ∀ e ∈ T, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hi : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (many : m ^ 2 ≤ T.card + h) (few : h + 1 < m) :
    ∀ p ∈ W₁, ∀ q ∈ W₂, let pred := fun s => s ∈ line[ℝ,p,q]
      (W₁.filter pred).card = 1 ∧ (W₂.filter pred).card = 1 ∧ (W₃.filter pred).card = 1 := by
  intro p hp q hq
  exact simple_of_no_five hp rb rg bg no5
    (chart_balanced w₁ w₂ w₃ rb rg bg chart T ht hi many few p hp q hq)

/-- The affine cubic used for the finite cyclic configurations. -/
noncomputable def cubicPoint (t : ℝ) : ℝ² :=
  WithLp.toLp 2 ![1 + t^2, t * (1 + t^2)]

private theorem cubic_y_ne {a b : ℝ} (h : a ≠ b) :
    cubicPoint a 1 ≠ cubicPoint b 1 := by
  change a*(1+a^2) ≠ b*(1+b^2)
  intro he
  have pos : 0 < 1 + a^2 + a*b + b^2 := by nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  exact h (sub_eq_zero.mp ((mul_eq_zero.mp (show (a-b)*(1+a^2+a*b+b^2)=0 by
    linear_combination he)).resolve_right pos.ne'))

private theorem line_det_iff {p q r : ℝ²} (hne : p 1 ≠ q 1) :
    r ∈ line[ℝ,p,q] ↔ (r 0-p 0)*(q 1-p 1) - (r 1-p 1)*(q 0-p 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hd
    refine ⟨(r 1-p 1)/(q 1-p 1),?_⟩
    ext i
    fin_cases i
    · change (r 1-p 1)/(q 1-p 1)*(q 0-p 0)+p 0 = r 0
      field_simp [sub_ne_zero.mpr hne.symm]
      linear_combination -hd
    · change (r 1-p 1)/(q 1-p 1)*(q 1-p 1)+p 1 = r 1
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
      ring

/-- Three distinct real parameters on the cubic determine collinear points
exactly when their pairwise products sum to one. -/
theorem cubic_chord_iff {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cubicPoint c ∈ line[ℝ,cubicPoint a,cubicPoint b] ↔ a*b+b*c+c*a = 1 := by
  rw [line_det_iff (cubic_y_ne hab)]
  change ((1+c^2)-(1+a^2))*(b*(1+b^2)-a*(1+a^2)) -
    (c*(1+c^2)-a*(1+a^2))*((1+b^2)-(1+a^2)) = 0 ↔ _
  rw [show ((1+c^2)-(1+a^2))*(b*(1+b^2)-a*(1+a^2)) -
    (c*(1+c^2)-a*(1+a^2))*((1+b^2)-(1+a^2)) =
    (b-a)*(c-a)*(c-b)*(1-(a*b+b*c+c*a)) by ring]
  simp [mul_eq_zero,sub_eq_zero, Ne.symm hab, Ne.symm hac, Ne.symm hbc, eq_comm]
  constructor <;> intro h <;> linarith

/-- No secant through two distinct cubic points contains a fourth cubic point. -/
theorem cubic_chord_unique_third {a b c d : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hc : cubicPoint c ∈ line[ℝ,cubicPoint a,cubicPoint b])
    (hd : cubicPoint d ∈ line[ℝ,cubicPoint a,cubicPoint b]) : c = d := by
  have h₁ := (cubic_chord_iff hab hac hbc).mp hc
  have h₂ := (cubic_chord_iff hab had hbd).mp hd
  have nz : a+b ≠ 0 := by
    intro eq
    have : b = -a := by linarith
    rw [this] at h₁
    nlinarith [sq_nonneg a]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a+b)*(c-d) = 0 by
    linear_combination h₁-h₂)).resolve_left nz)

/-- Cotangent parameters turn collinearity on the cubic into addition of
angles modulo π. -/
theorem cubic_trigonometric_chord {a b c : ℝ} (ha : Real.sin a ≠ 0)
    (hb : Real.sin b ≠ 0) (hc : Real.sin c ≠ 0)
    (hab : Real.cos a / Real.sin a ≠ Real.cos b / Real.sin b)
    (hac : Real.cos a / Real.sin a ≠ Real.cos c / Real.sin c)
    (hbc : Real.cos b / Real.sin b ≠ Real.cos c / Real.sin c) :
    cubicPoint (Real.cos c / Real.sin c) ∈
      line[ℝ,cubicPoint (Real.cos a / Real.sin a),cubicPoint (Real.cos b / Real.sin b)] ↔
      Real.sin (a+b+c) = 0 := by
  rw [cubic_chord_iff hab hac hbc]
  field_simp [ha,hb,hc]
  simp only [Real.sin_add,Real.cos_add]
  constructor <;> intro h <;> linear_combination h


private noncomputable def regularAngle (N i : ℤ) : ℝ := (i : ℝ) / N * Real.pi

private theorem regularAngle_bounds {N i : ℤ} (hi : 0 < i) (hiN : i < N) :
    0 < regularAngle N i ∧ regularAngle N i < Real.pi := by
  unfold regularAngle
  have ineg : 0 < (i : ℝ) := by exact_mod_cast hi
  have im : (i : ℝ) < N := by exact_mod_cast hiN
  have npos := lt_trans ineg im
  exact ⟨by positivity, (mul_lt_mul_of_pos_right ((div_lt_one npos).mpr im) Real.pi_pos).trans_eq (one_mul _)⟩

private noncomputable def regularParameter (N i : ℤ) : ℝ :=
  Real.cos (regularAngle N i) / Real.sin (regularAngle N i)

private theorem regularParameter_inj {N i j : ℤ} (hi : 0 < i) (hiN : i < N)
    (hj : 0 < j) (hjN : j < N) (he : regularParameter N i = regularParameter N j) : i = j := by
  obtain ⟨ai,bi⟩ := regularAngle_bounds hi hiN
  obtain ⟨aj,bj⟩ := regularAngle_bounds hj hjN
  have si := (Real.sin_pos_of_pos_of_lt_pi ai bi).ne'
  have sj := (Real.sin_pos_of_pos_of_lt_pi aj bj).ne'
  have he' := (div_eq_div_iff si sj).mp he
  have hsin : Real.sin (regularAngle N i - regularAngle N j) = 0 := by
    rw [Real.sin_sub]
    linear_combination -he'
  have eq := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith : -Real.pi < regularAngle N i - regularAngle N j)
    (by linarith : regularAngle N i - regularAngle N j < Real.pi)).mp hsin
  unfold regularAngle at eq
  have nz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [nz] at eq
  exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (show (i : ℝ)*Real.pi = j*Real.pi by linarith))

/-- The regular cyclic array on the cubic. Indices from 1 to N-1 give
distinct real affine points. -/
noncomputable def regularCubicPoint (N i : ℤ) : ℝ² := cubicPoint (regularParameter N i)

/-- Three distinct indices in the regular cyclic array yield a marked
collinearity if and only if their sum is zero modulo N. -/
theorem regular_cubic_chord {N i j k : ℤ} (hi : 0 < i) (hiN : i < N)
    (hj : 0 < j) (hjN : j < N) (hk : 0 < k) (hkN : k < N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    regularCubicPoint N k ∈ line[ℝ,regularCubicPoint N i,regularCubicPoint N j] ↔ N ∣ i+j+k := by
  have hs (i : ℤ) (h : 0 < i) (hh : i < N) := (Real.sin_pos_of_pos_of_lt_pi
    (regularAngle_bounds h hh).1 (regularAngle_bounds h hh).2).ne'
  rw [regularCubicPoint,regularCubicPoint,regularCubicPoint,regularParameter,regularParameter,regularParameter,
    cubic_trigonometric_chord (hs i hi hiN) (hs j hj hjN) (hs k hk hkN)
      (fun eq => hij (regularParameter_inj hi hiN hj hjN eq))
      (fun eq => hik (regularParameter_inj hi hiN hk hkN eq))
      (fun eq => hjk (regularParameter_inj hj hjN hk hkN eq)), Real.sin_eq_zero_iff]
  unfold regularAngle
  have nz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    field_simp [nz] at he
    have h : (i:ℝ)+j+k = (N:ℝ)*e := by linear_combination -he
    exact_mod_cast h
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    have h : (i:ℝ)+j+k = (N:ℝ)*e := by exact_mod_cast he
    field_simp [nz]
    linear_combination -h

theorem regular_point_inj {N i j : ℤ} (hi : 0 < i) (hiN : i < N)
    (hj : 0 < j) (hjN : j < N) (he : regularCubicPoint N i = regularCubicPoint N j) : i = j := by
  apply regularParameter_inj hi hiN hj hjN
  by_contra hn
  exact cubic_y_ne hn (congrArg (fun (v : ℝ²) => v 1) he)

theorem regular_secant_unique {N a b c d : ℤ} (ha : 0 < a) (haN : a < N)
    (hb : 0 < b) (hbN : b < N) (hc : 0 < c) (hcN : c < N) (hd : 0 < d) (hdN : d < N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (h₁ : regularCubicPoint N c ∈ line[ℝ,regularCubicPoint N a,regularCubicPoint N b])
    (h₂ : regularCubicPoint N d ∈ line[ℝ,regularCubicPoint N a,regularCubicPoint N b]) : c = d := by
  apply regularParameter_inj hc hcN hd hdN
  apply cubic_chord_unique_third _ _ _ _ _ h₁ h₂
  all_goals intro he
  · exact hab (regularParameter_inj ha haN hb hbN he)
  · exact hac (regularParameter_inj ha haN hc hcN he)
  · exact hbc (regularParameter_inj hb hbN hc hcN he)
  · exact had (regularParameter_inj ha haN hd hdN he)
  · exact hbd (regularParameter_inj hb hbN hd hdN he)

end MarkedTriples
