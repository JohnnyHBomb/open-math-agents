import MarkedTriples

/-! A degree-three polynomial captures all but one point of the displaced regular arrays. -/

namespace MarkedTriples
open MvPolynomial EuclideanGeometry
open scoped EuclideanGeometry

/-- Equation of the parametrized affine cubic used in the sharpness construction. -/
noncomputable def arrayPolynomial : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 3 - X 0 ^ 2 - X 1 ^ 2

theorem arrayPolynomial_nonzero : arrayPolynomial ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.eval ![(0 : ℝ), 1]) h
  norm_num [arrayPolynomial] at e

theorem arrayPolynomial_degree : arrayPolynomial.totalDegree ≤ 3 := by
  have monomial (i : Fin 2) (n : ℕ) : ((X i : MvPolynomial (Fin 2) ℝ)^n).totalDegree ≤ n := by
    exact (totalDegree_pow (X i : MvPolynomial (Fin 2) ℝ) n).trans_eq (by simp)
  unfold arrayPolynomial
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    exact max_le (monomial 0 3) ((monomial 0 2).trans (by decide))
  · exact (monomial 1 2).trans (by decide)

theorem arrayPolynomial_vanishes (t : ℝ) :
    eval (fun j => cubicPoint t j) arrayPolynomial = 0 := by
  simp [arrayPolynomial,cubicPoint]
  ring

/-- Every finite sample of a regular array and one extra point satisfies the
polynomial-capture conclusion with degree three and at most one exception. -/
theorem cubic_capture_of_displacement (N : ℤ) (x : ℝ²) (S : Finset ℝ²)
    (h : (S : Set ℝ²) ⊆ insert x {p | ∃ i : ℤ, 0 < i ∧ i < N ∧ p = regularCubicPoint N i}) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
      S.card-1 ≤ (S.filter (fun p => eval (fun j => p j) F = 0)).card := by
  classical
  refine ⟨arrayPolynomial,arrayPolynomial_nonzero,arrayPolynomial_degree,?_⟩
  apply Finset.pred_card_le_card_erase.trans
  apply Finset.card_le_card
  intro p hp
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
  obtain ⟨i,_,_,rfl⟩ := (h mem).resolve_left ne
  exact Finset.mem_filter.mpr ⟨mem,arrayPolynomial_vanishes _⟩

end MarkedTriples
