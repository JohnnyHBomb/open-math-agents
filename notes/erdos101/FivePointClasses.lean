import IntegerPlane

/-! Fifteen integer points at the exact five-per-color near-completion threshold. -/

namespace FivePointClasses
open EuclideanGeometry IntegerPlane

def red : Fin 5 → ℤ × ℤ := ![(0,2),(-5,-4),(5,-4),(6,0),(-6,0)]
def blue : Fin 5 → ℤ × ℤ := ![(0,1),(2,-2),(-2,-2),(15,0),(-15,0)]
def green : Fin 5 → ℤ × ℤ := ![(0,-3),(30,6),(-30,6),(1,0),(-1,0)]

abbrev Pair := Fin 5 × Fin 5

noncomputable def carrier (a : Pair) : AffineSubspace ℝ ℝ² := line[ℝ,point (red a.1),point (blue a.2)]

def canonical (a : Pair) : Pair := if 3 ≤ a.1.val ∧ 3 ≤ a.2.val then (3,3) else a

theorem distinct_points :
    Function.Injective red ∧ Function.Injective blue ∧ Function.Injective green ∧
    ∀ i j, red i ≠ blue j ∧ red i ≠ green j ∧ blue i ≠ green j := by decide

private theorem incidence (a : Pair) (p : ℤ × ℤ) :
    point p ∈ carrier a ↔ det (red a.1) (blue a.2) p = 0 :=
  IntegerPlane.mem_line (distinct_points.2.2.2 a.1 a.2).1 p

theorem carrier_eq (a b : Pair) : carrier a = carrier b ↔ canonical a = canonical b := by
  have test : (det (red a.1) (blue a.2) (red b.1) = 0 ∧
      det (red a.1) (blue a.2) (blue b.2) = 0) ↔ canonical a = canonical b :=
    (by decide : ∀ a b : Pair,
      (det (red a.1) (blue a.2) (red b.1) = 0 ∧
        det (red a.1) (blue a.2) (blue b.2) = 0) ↔ canonical a = canonical b) a b
  rw [← test, ← incidence, ← incidence]
  constructor
  · rintro eq
    rw [eq]
    exact ⟨left_mem_affineSpan_pair ..,right_mem_affineSpan_pair ..⟩
  · rintro ⟨hr,hb⟩
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hr hb
      (fun eq => (distinct_points.2.2.2 b.1 b.2).1 (point_injective eq))).symm

theorem all_pairs_complete (a : Pair) : ∃ k, point (green k) ∈ carrier a := by
  obtain ⟨k,hk⟩ := (by decide : ∀ u : Pair, ∃ k, det (red u.1) (blue u.2) (green k) = 0) a
  exact ⟨k,(incidence a _).mpr hk⟩

open scoped Classical in
/-- Exactly 22 distinct real lines are determined by the 25 red-blue pairs. Each is rainbow. -/
theorem distinct_rainbow_lines : (Finset.univ.image carrier).card = 22 := by
  classical
  let reps := Finset.univ.filter (fun a : Pair => canonical a = a)
  have fixes (a : Pair) : canonical (canonical a) = canonical a := (by decide : ∀ a, canonical (canonical a) = canonical a) a
  have eq : Finset.univ.image carrier = reps.image carrier := by
    ext l
    constructor
    · rintro h
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨canonical a,Finset.mem_filter.mpr ⟨Finset.mem_univ _, fixes a⟩,
        (carrier_eq ..).mpr (fixes a)⟩
    · intro hl
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  rw [eq, Finset.card_image_of_injOn]
  · change (Finset.univ.filter (fun a : Pair => canonical a = a)).card = 22
    decide
  · intro a ha b hb e
    exact (Finset.mem_filter.mp ha).2.symm.trans (((carrier_eq a b).mp e).trans (Finset.mem_filter.mp hb).2)

open scoped Classical in
theorem color_multiplicities (a : Pair) :
    let n := if canonical a = (3,3) then 2 else 1
    (Finset.univ.filter (fun i => point (red i) ∈ carrier a)).card = n ∧
    (Finset.univ.filter (fun i => point (blue i) ∈ carrier a)).card = n ∧
    (Finset.univ.filter (fun i => point (green i) ∈ carrier a)).card = n := by
  classical
  have counts (f : Fin 5 → ℤ × ℤ) :
      (Finset.univ.filter (fun i => point (f i) ∈ carrier a)).card =
      (Finset.univ.filter (fun i => det (red a.1) (blue a.2) (f i) = 0)).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidence]
  rw [counts red,counts blue,counts green]
  exact (by decide : ∀ a : Pair, let n := if canonical a = (3,3) then 2 else 1
    (Finset.univ.filter (fun i => det (red a.1) (blue a.2) (red i) = 0)).card = n ∧
    (Finset.univ.filter (fun i => det (red a.1) (blue a.2) (blue i) = 0)).card = n ∧
    (Finset.univ.filter (fun i => det (red a.1) (blue a.2) (green i) = 0)).card = n) a

end FivePointClasses
