import BroadSets

/-!
# Inspect the two implications on exactly the same proposition

Both endpoints below use the universe of small types. The source proof of
the positive implication is more general. Expose the submeasure assumptions,
use non-countability instead of cardinal comparisons, and spell out the
forcing principle required for the negative implication.
-/

open Cardinal Filter

namespace Inspection

def Question : Prop :=
  ∀ (A : Type) [CompleteBooleanAlgebra A] (ρ : A → ℝ),
    (∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable) →
    (Monotone ρ ∧ (∀ a, 0 ≤ ρ a ∧ ρ a ≤ 1) ∧
     (∀ a, ρ a = 0 ↔ a = ⊥) ∧ (∀ a b, ρ (a ⊔ b) ≤ ρ a + ρ b) ∧
     ∀ a : ℕ → A, Antitone a → (⨅ n, a n) = ⊥ →
       Tendsto (fun n ↦ ρ (a n)) atTop (nhds 0)) →
    (∀ a : A, ¬ IsAtom a) → Nontrivial A →
    ∃ B : Set A, ¬ B.Countable ∧ ⊥ ∉ B ∧
      (∀ ε > 0, ∃ b ∈ B, ρ b < ε) ∧
      ∀ S : Set A, S ⊆ B → ¬ S.Countable → sInf S = ⊥ ∧ sSup S = sSup B

theorem same : Question ↔ OMA.S_mo_497795.Assertion.{0} := by
  simp only [Question, OMA.S_mo_497795.Assertion, OMA.S_mo_497795.IsMaharamSubmeasure,
    Broad.big, Set.mem_Icc]

theorem yes (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Question :=
  same.mpr (Broad.underCH ch)

theorem no (martin :
    ∀ (P : Type) [PartialOrder P] [Nonempty P],
      (∀ S : Set P, S.Pairwise (fun p q => ¬ ∃ z : P, z ≤ p ∧ z ≤ q) → S.Countable) →
      ∀ (I : Type), #I ≤ ℵ₁ → ∀ D : I → Set P,
        (∀ i p, ∃ q ∈ D i, q ≤ p) →
        ∃ G : Set P, G.Nonempty ∧ IsUpperSet G ∧
          (∀ p ∈ G, ∀ q ∈ G, ∃ z ∈ G, z ≤ p ∧ z ≤ q) ∧
          ∀ i, (G ∩ D i).Nonempty) : ¬ Question :=
  fun h => Broad.underMA martin (same.mp h)

end Inspection

#print axioms Broad.tiny
#print axioms Broad.refine_list
#print axioms Broad.split
#print axioms Broad.thin
#print axioms Broad.thin_seq
#print axioms Broad.schedule
#print axioms Broad.build
#print axioms Broad.hit
#print axioms Broad.underCH
#print axioms Broad.condensation
#print axioms Broad.directed_bound
#print axioms Broad.lower_bound
#print axioms Broad.no_broad
#print axioms Broad.Lebesgue.instComplete
#print axioms Broad.Lebesgue.valid
#print axioms Broad.Lebesgue.atomless
#print axioms Broad.Lebesgue.mesh
#print axioms Broad.Lebesgue.ccc
#print axioms Broad.underMA
#print axioms Inspection.same
#print axioms Inspection.yes
#print axioms Inspection.no
