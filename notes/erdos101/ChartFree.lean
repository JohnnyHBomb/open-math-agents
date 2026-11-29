import MarkedTriples

/-! Transport the near-complete incidence theorem to any finite configuration in the real plane.
The separating-slope proof is adapted from the project's Erdős 101 R1.H1.R3.H2.R2.H3 proof.
The affine transport lemmas are adapted from its R2.H1.R3.H2.R2.H2.R4 reduction. -/

namespace MarkedTriples

open EuclideanGeometry
open scoped EuclideanGeometry Classical

private theorem separating_slope : ∀ S : Finset ℝ², ∃ t : ℝ,
    ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q := by
  intro S
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((S.product S).image (fun pq => (pq.2 0-pq.1 0)/(pq.1 1-pq.2 1)))
  refine ⟨t,?_⟩
  intro p hp q hq he
  by_cases h : p 1 = q 1
  · ext i
    fin_cases i <;> simp_all
  · have ht' : t = (q 0-p 0)/(p 1-q 1) := (eq_div_iff (sub_ne_zero.mpr h)).mpr (by nlinarith [he])
    exact (ht (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,ht'.symm⟩)).elim

private lemma map_line_eq (e : ℝ² ≃ₗ[ℝ] ℝ²) (p q : ℝ²) :
    (line[ℝ, p, q]).map e.toLinearMap.toAffineMap = line[ℝ, e p, e q] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl


private lemma map_affineSubspace_injective (e : ℝ² ≃ₗ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toLinearMap.toAffineMap) := by
  intro L1 L2 h
  dsimp only at h
  ext x
  have hx : e x ∈ L1.map e.toLinearMap.toAffineMap ↔ e x ∈ L2.map e.toLinearMap.toAffineMap := by
    rw [h]
  constructor
  · intro hx1
    obtain ⟨y, hy2, hy⟩ := hx.mp ⟨x, hx1, rfl⟩
    rwa [← e.injective hy]
  · intro hx2
    obtain ⟨y, hy1, hy⟩ := hx.mpr ⟨x, hx2, rfl⟩
    rwa [← e.injective hy]


private noncomputable def shear (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun x := x + (t * x 1) • EuclideanSpace.single 0 (1 : ℝ)
  invFun x := x - (t * x 1) • EuclideanSpace.single 0 (1 : ℝ)
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' r x := by ext i; fin_cases i <;> simp; ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

private theorem mem_line_equiv (e : ℝ² ≃ₗ[ℝ] ℝ²) (p q x : ℝ²) :
    e x ∈ line[ℝ, e p, e q] ↔ x ∈ line[ℝ, p, q] := by
  rw [← map_line_eq]
  exact ⟨fun ⟨y,hy,he⟩ => e.injective he ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩

theorem every_pair_balanced {W₁ W₂ W₃ : Finset ℝ²} {m h : ℕ}
    (w₁ : W₁.card = m) (w₂ : W₂.card = m) (w₃ : W₃.card = m)
    (rb : Disjoint W₁ W₂) (rg : Disjoint W₁ W₃) (bg : Disjoint W₂ W₃)
    (T : Finset (ℝ² × ℝ² × ℝ²))
    (ht : ∀ e ∈ T, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hi : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (many : m ^ 2 ≤ T.card + h) (few : h + 1 < m) :
    ∀ p ∈ W₁, ∀ q ∈ W₂, let pred := fun s => s ∈ line[ℝ,p,q]
      (W₁.filter pred).card = (W₂.filter pred).card ∧ (W₂.filter pred).card = (W₃.filter pred).card := by
  classical
  let S := W₁ ∪ W₂ ∪ W₃
  obtain ⟨t, ht'⟩ := separating_slope S
  let e := shear t
  let b := e.toEquiv.toEmbedding
  let triple := e.toEquiv.prodCongr (e.toEquiv.prodCongr e.toEquiv)
  have un : W₁.map b ∪ W₂.map b ∪ W₃.map b = S.map b := by simp only [S, Finset.map_union]
  have image : (↑(S.map b) : Set ℝ²) = e '' (S : Set ℝ²) := by ext x; simp [b]
  have chart : (↑(S.map b) : Set ℝ²).InjOn (fun x => x 0) := by
    rw [image]
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
    apply congrArg e
    exact ht' p hp q hq (by simpa [e, shear] using he)
  have marks : ∀ u ∈ T.map triple.toEmbedding,
      u.1 ∈ W₁.map b ∧ u.2.1 ∈ W₂.map b ∧ u.2.2 ∈ W₃.map b ∧ u.2.2 ∈ line[ℝ,u.1,u.2.1] := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨h1,h2,h3,hL⟩ := ht v hv
    exact ⟨Finset.mem_map.mpr ⟨_,h1,rfl⟩, Finset.mem_map.mpr ⟨_,h2,rfl⟩,
      Finset.mem_map.mpr ⟨_,h3,rfl⟩, (mem_line_equiv e _ _ _).mpr hL⟩
  have inj : (↑(T.map triple.toEmbedding) : Set (ℝ² × ℝ² × ℝ²)).InjOn
      (fun u => line[ℝ,u.1,u.2.1]) := by
    intro u hu v hv eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b₀,hb,rfl⟩ := Finset.mem_map.mp hv
    apply congrArg triple.toEmbedding
    apply hi ha hb
    apply map_affineSubspace_injective e
    change line[ℝ, e a.1, e a.2.1] = line[ℝ, e b₀.1, e b₀.2.1] at eq
    simpa only [map_line_eq] using eq
  have result := chart_balanced
    (w₁ := (Finset.card_map _).trans w₁) (w₂ := (Finset.card_map _).trans w₂)
    (w₃ := (Finset.card_map _).trans w₃) ((Finset.disjoint_map b).mpr rb)
    ((Finset.disjoint_map b).mpr rg) ((Finset.disjoint_map b).mpr bg)
    (by rw [un]; exact chart) _ marks inj (by simpa using many) few
  intro p hp q hq
  have ans := result (e p) (Finset.mem_map.mpr ⟨_, hp, rfl⟩) (e q) (Finset.mem_map.mpr ⟨_,hq,rfl⟩)
  have cnt (W : Finset ℝ²) : ((W.map b).filter (fun s => s ∈ line[ℝ,e p,e q])).card =
      (W.filter (fun s => s ∈ line[ℝ,p,q])).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext x
    simp [b, mem_line_equiv]
  exact (by simpa only [cnt] using ans)

theorem every_pair_completes {W₁ W₂ W₃ : Finset ℝ²} {m h : ℕ}
    (w₁ : W₁.card = m) (w₂ : W₂.card = m) (w₃ : W₃.card = m)
    (rb : Disjoint W₁ W₂) (rg : Disjoint W₁ W₃) (bg : Disjoint W₂ W₃)
    (no5 : NonCollinearFor 5 ((W₁ ∪ W₂ ∪ W₃ : Finset ℝ²) : Set ℝ²))
    (T : Finset (ℝ² × ℝ² × ℝ²))
    (ht : ∀ e ∈ T, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hi : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (many : m ^ 2 ≤ T.card + h) (few : h + 1 < m) :
    ∀ p ∈ W₁, ∀ q ∈ W₂, let pred := fun s => s ∈ line[ℝ,p,q]
      (W₁.filter pred).card = 1 ∧ (W₂.filter pred).card = 1 ∧ (W₃.filter pred).card = 1 := by
  intro p hp q hq
  exact simple_of_no_five hp rb rg bg no5
    (every_pair_balanced w₁ w₂ w₃ rb rg bg T ht hi many few p hp q hq)

end MarkedTriples
