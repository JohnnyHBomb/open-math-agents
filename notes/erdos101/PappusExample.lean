import Mathlib
import FormalConjecturesForMathlib.Geometry.«2d»

namespace PappusExample

open EuclideanGeometry

def coordinates : Fin 9 → ℤ × ℤ :=
  ![(1200,0), (0,120), (312,48), (120,0), (240,120), (225,45), (360,0), (600,120), (80,40)]

noncomputable def point (i : Fin 9) : ℝ² :=
  WithLp.toLp 2 ![((coordinates i).1 : ℝ), ((coordinates i).2 : ℝ)]

def red (i : Fin 3) : Fin 9 := ⟨i, by omega⟩
def blue (i : Fin 3) : Fin 9 := ⟨i.val + 3, by omega⟩
def green (i : Fin 3) : Fin 9 := ⟨i.val + 6, by omega⟩

def determinant (i j k : Fin 9) : ℤ :=
  let p := coordinates i
  let q := coordinates j
  let s := coordinates k
  (s.1-p.1)*(q.2-p.2) - (s.2-p.2)*(q.1-p.1)

private theorem distinctX : Function.Injective (fun i => (coordinates i).1) := by decide

theorem point_injective : Function.Injective point := by
  intro i j eq
  apply distinctX
  have h := congrArg (fun p : ℝ² => p 0) eq
  change ((coordinates i).1 : ℝ) = ((coordinates j).1 : ℝ) at h
  exact_mod_cast h

/-- For the nine indexed points, the integer determinant tests membership in the actual real affine line. -/
theorem mem_line {i j : Fin 9} (hij : i ≠ j) (k : Fin 9) :
    point k ∈ line[ℝ,point i,point j] ↔ determinant i j k = 0 := by
  let p := point i
  let q := point j
  let r := point k
  have ne : q 0-p 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    change ((coordinates j).1 : ℝ) ≠ ((coordinates i).1 : ℝ)
    exact_mod_cast (fun h => hij (distinctX h).symm : (coordinates j).1 ≠ (coordinates i).1)
  have geom : r ∈ line[ℝ,p,q] ↔ (r 0-p 0)*(q 1-p 1) - (r 1-p 1)*(q 0-p 0) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t,ht⟩
      rw [← ht]
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro h
      refine ⟨(r 0-p 0)/(q 0-p 0),?_⟩
      ext l
      fin_cases l
      · change (r 0-p 0)/(q 0-p 0)*(q 0-p 0)+p 0 = r 0
        rw [div_mul_cancel₀ _ ne]
        ring
      · change (r 0-p 0)/(q 0-p 0)*(q 1-p 1)+p 1 = r 1
        field_simp [ne]
        linear_combination h
  rw [geom]
  change (((coordinates k).1:ℝ)-(coordinates i).1)*((coordinates j).2-(coordinates i).2) -
    ((coordinates k).2-(coordinates i).2)*((coordinates j).1-(coordinates i).1)=0 ↔ _
  unfold determinant
  norm_cast

abbrev Triple := Fin 3 × Fin 3 × Fin 3

def markedIndices : Finset Triple :=
  {(0,0,0),(1,0,2),(1,1,1),(1,2,0),(2,0,1),(2,1,0),(2,2,2)}

noncomputable def carrier (a : Fin 3 × Fin 3) : AffineSubspace ℝ ℝ² :=
  line[ℝ,point (red a.1),point (blue a.2)]

private theorem rb_ne (i j : Fin 3) : red i ≠ blue j := by
  change (⟨i.val,_⟩ : Fin 9) ≠ ⟨j.val+3,_⟩
  intro h
  have e : i.val = j.val+3 := congrArg Fin.val h
  omega

/-- Exactly the seven displayed red-blue-green triples are collinear in the real plane. -/
theorem rainbow_iff (i j k : Fin 3) :
    point (green k) ∈ carrier (i,j) ↔ (i,j,k) ∈ markedIndices := by
  rw [carrier, mem_line (rb_ne i j)]
  exact (by decide : ∀ i j k : Fin 3,
    determinant (red i) (blue j) (green k) = 0 ↔ (i,j,k) ∈ markedIndices) i j k

theorem incomplete_pair (k : Fin 3) : point (green k) ∉ carrier (0,1) := by
  rw [rainbow_iff]
  exact (by decide : ∀ k : Fin 3, (0,1,k) ∉ markedIndices) k

theorem carriers_injective : Function.Injective carrier := by
  intro a b eq
  have geom (i : Fin 9) (h : point i ∈ carrier b) : determinant (red a.1) (blue a.2) i = 0 :=
    (mem_line (rb_ne a.1 a.2) i).mp (show point i ∈ carrier a from eq.symm ▸ h)
  have r := geom (red b.1) (left_mem_affineSpan_pair ..)
  have s := geom (blue b.2) (right_mem_affineSpan_pair ..)
  exact (by decide : ∀ a b : Fin 3 × Fin 3,
    determinant (red a.1) (blue a.2) (red b.1) = 0 →
    determinant (red a.1) (blue a.2) (blue b.2) = 0 → a = b) a b r s

noncomputable def rainbowLines : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (Finset.univ.filter (fun a : Fin 3 × Fin 3 =>
    ∃ k : Fin 3, point (green k) ∈ carrier a)).image carrier

/-- The configuration has exactly seven distinct real affine rainbow lines. -/
theorem seven_lines : rainbowLines.card = 7 := by
  classical
  rw [rainbowLines, Finset.card_image_of_injective _ carriers_injective]
  have eq : (Finset.univ.filter (fun a : Fin 3 × Fin 3 => ∃ k, point (green k) ∈ carrier a)) =
      Finset.univ.filter (fun a : Fin 3 × Fin 3 => ∃ k, (a.1,a.2,k) ∈ markedIndices) := by
    ext a
    rcases a with ⟨i,j⟩
    simp [rainbow_iff]
  rw [eq]
  decide

open scoped Classical in
/-- Every real affine line through two distinct input points contains at most three input points. -/
theorem line_occupancy (i j : Fin 9) (hne : i ≠ j) :
    (Finset.univ.filter (fun k : Fin 9 => point k ∈ line[ℝ,point i,point j])).card ≤ 3 := by
  classical
  have eq : (Finset.univ.filter (fun k : Fin 9 => point k ∈ line[ℝ,point i,point j])) =
      Finset.univ.filter (fun k : Fin 9 => determinant i j k = 0) := by
    ext k
    simp [mem_line hne]
  rw [eq]
  exact (by decide : ∀ i j : Fin 9, i ≠ j →
    (Finset.univ.filter (fun k : Fin 9 => determinant i j k = 0)).card ≤ 3) i j hne

/-- No four of the nine distinct real points are collinear. -/
theorem no_four : NonCollinearFor 4 (Set.range point) := by
  classical
  intro A hA _ hcard hcol
  obtain ⟨p,hp,q,hq,hne⟩ := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp
    (show 1 < A.ncard by omega)).1
  obtain ⟨i,rfl⟩ := hA hp
  obtain ⟨j,rfl⟩ := hA hq
  let J := Finset.univ.filter (fun k : Fin 9 => point k ∈ line[ℝ,point i,point j])
  have sub : A ⊆ point '' (J : Set (Fin 9)) := by
    intro r hr
    obtain ⟨k,rfl⟩ := hA hr
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcol.mem_affineSpan_of_mem_of_ne hp hq hr hne⟩,rfl⟩
  have bound := Set.ncard_le_ncard sub (J.finite_toSet.image point)
  rw [Set.ncard_image_of_injective _ point_injective] at bound
  have bound2 : A.ncard ≤ J.card := by simpa using bound
  have cap : J.card ≤ 3 := line_occupancy i j (fun e => hne (congrArg point e))
  omega

noncomputable def colorClass (f : Fin 3 → Fin 9) : Finset ℝ² := by
  classical
  exact Finset.univ.image (point ∘ f)

noncomputable def markedPoint (e : Triple) : ℝ² × ℝ² × ℝ² :=
  (point (red e.1), point (blue e.2.1), point (green e.2.2))

noncomputable def markedTriples : Finset (ℝ² × ℝ² × ℝ²) := by
  classical
  exact markedIndices.image markedPoint

private lemma color_card {f : Fin 3 → Fin 9} (h : Function.Injective f) : (colorClass f).card = 3 := by
  rw [colorClass, Finset.card_image_of_injective _ (point_injective.comp h)]
  decide

private theorem color_disjoint {f g : Fin 3 → Fin 9} (h : ∀ i j, f i ≠ g j) :
    Disjoint (colorClass f) (colorClass g) := by
  apply Finset.disjoint_left.mpr
  intro p hf hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hg
  exact h i j (point_injective eq.symm)

private theorem markedPoint_inj : Function.Injective markedPoint := by
  intro a b eq
  have r := point_injective (congrArg Prod.fst eq)
  have s := point_injective (congrArg (fun x => x.2.1) eq)
  have t := point_injective (congrArg (fun x => x.2.2) eq)
  have hr : Function.Injective red := by decide
  have hb : Function.Injective blue := by decide
  have hg : Function.Injective green := by decide
  exact Prod.ext (hr r) (Prod.ext (hb s) (hg t))

private theorem color_mem (f : Fin 3 → Fin 9) (i : Fin 3) : point (f i) ∈ colorClass f :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem color_subset (f : Fin 3 → Fin 9) : (colorClass f : Set ℝ²) ⊆ Set.range point := by
  rintro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨f i,rfl⟩

private theorem pair_index_inj : ∀ a ∈ markedIndices, ∀ b ∈ markedIndices,
    (a.1,a.2.1) = (b.1,b.2.1) → a = b := by decide

private theorem marked_carriers : (markedTriples : Set (ℝ² × ℝ² × ℝ²)).InjOn
    (fun e => line[ℝ,e.1,e.2.1]) := by
  classical
  intro e he f hf eq
  change e ∈ markedIndices.image markedPoint at he
  change f ∈ markedIndices.image markedPoint at hf
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
  change carrier (a.1,a.2.1) = carrier (b.1,b.2.1) at eq
  exact congrArg markedPoint (pair_index_inj a ha b hb (carriers_injective eq))

/-- The nine concrete points satisfy the near-completion input conditions at deficit two,
and one red-blue pair in those same point sets misses the green class. -/
theorem finite_configuration :
    let R := colorClass red
    let B := colorClass blue
    let G := colorClass green
    let T := markedTriples
    R.card = 3 ∧ B.card = 3 ∧ G.card = 3 ∧ Disjoint R B ∧ Disjoint R G ∧ Disjoint B G ∧
      NonCollinearFor 4 ((R ∪ B ∪ G : Finset ℝ²) : Set ℝ²) ∧
      T.card = 7 ∧
      (∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B ∧ e.2.2 ∈ G ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1]) ∧
      ((T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) ∧
      (∃ p ∈ R, ∃ q ∈ B, ∀ s ∈ G, s ∉ line[ℝ,p,q]) := by
  classical
  refine ⟨color_card (by decide), color_card (by decide), color_card (by decide),
    color_disjoint rb_ne,color_disjoint (by decide),color_disjoint (by decide),?_,?_,?_,marked_carriers,?_⟩
  · apply NonCollinearFor.subset _ no_four
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_union.mp h with r | b
      · exact color_subset red r
      · exact color_subset blue b
    · exact color_subset green h
  · rw [markedTriples, Finset.card_image_of_injective _ markedPoint_inj]
    decide
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact ⟨color_mem red _,color_mem blue _,color_mem green _,(rainbow_iff ..).mpr ha⟩
  · refine ⟨point (red 0),color_mem _ _,point (blue 1),color_mem _ _,?_⟩
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact incomplete_pair i

/-- The given coordinate chart separates all nine points. -/
theorem coordinate_chart : (Set.range point).InjOn (fun p => p 0) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  apply congrArg point
  apply distinctX
  change ((coordinates i).1 : ℝ) = ((coordinates j).1 : ℝ) at h
  exact_mod_cast h

/-- The five-point incidence cap in the near-completion theorem holds for this example. -/
theorem no_five : NonCollinearFor 5 (Set.range point) := by
  intro A hA hf hc hcol
  obtain ⟨S,hS,hs⟩ := Set.exists_subset_card_eq (show 4 ≤ A.ncard by omega)
  exact no_four S (hS.trans hA) (hf.subset hS) hs (hcol.subset hS)

end PappusExample
