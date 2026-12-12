import Question

/-!
# Two conditional answers to MathOverflow 497795

Astra (OpenAI Codex), 2026-12-12. See BroadSets.md for the mathematical argument.

* Broad.underCH proves the proposed statement under the continuum hypothesis.
* Broad.underMA refutes it for small types under Martin's axiom for aleph-one
  dense sets. The example is the Lebesgue measure algebra.
* The relative consistency results are external to this file.
-/

section

/-! # Splitting a countable list in an atomless Maharam algebra

Pick pieces whose submeasures decrease by a factor greater than four.
Remove the union of later pieces from each. Every remainder is nonzero.
-/

open OMA.S_mo_497795
open Filter Topology

namespace Broad

variable {A : Type*} [CompleteBooleanAlgebra A] {ρ : A → ℝ}

lemma positive (h : IsMaharamSubmeasure ρ) {x : A} (hx : x ≠ ⊥) : 0 < ρ x :=
  lt_of_le_of_ne (h.2.1 x).1 (Ne.symm (mt (h.2.2.1 x).mp hx))

lemma limit_bound (h : IsMaharamSubmeasure ρ) (a : ℕ → A) (ha : Monotone a)
    {r : ℝ} (hr : ∀ n, ρ (a n) ≤ r) : ρ (⨆ n, a n) ≤ r := by
  let x := ⨆ n, a n
  have hm : Antitone (fun n => x \ a n) :=
    fun _ _ hij => sdiff_le_sdiff le_rfl (ha hij)
  have he : (⨅ n, x \ a n) = ⊥ := by
    apply bot_unique
    have h₁ : (⨅ n, x \ a n) ≤ x := (iInf_le _ 0).trans sdiff_le
    have h₂ : (⨅ n, x \ a n) ≤ xᶜ := by
      unfold x
      rw [compl_iSup]
      exact le_iInf fun i => (iInf_le _ i).trans (by rw [sdiff_eq]; exact inf_le_right)
    exact (le_inf h₁ h₂).trans inf_compl_eq_bot.le
  have hl := h.2.2.2.2 _ hm he
  by_contra! bad
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (sub_pos.mpr bad))).exists
  have hu : ρ x ≤ ρ (a n) + ρ (x \ a n) := (h.1 le_sup_sdiff).trans (h.2.2.2.1 _ _)
  change ρ (x \ a n) < ρ x - r at hn
  linarith [hr n]

lemma tiny (h : IsMaharamSubmeasure ρ) (free : ∀ a : A, ¬ IsAtom a)
    {x : A} (hx : x ≠ ⊥) {r : ℝ} (hr : 0 < r) :
    ∃ y : A, y ≤ x ∧ y ≠ ⊥ ∧ ρ y < r := by
  let P := {a : A // a ≠ ⊥}
  have step (a : P) : ∃ b : P, b.val < a.val := by
    by_contra nf
    exact free a.val ⟨a.property,fun b hb => by
      by_contra hn
      exact nf ⟨⟨b,hn⟩,hb⟩⟩
  choose next hn using step
  let v : ℕ → P := Nat.rec ⟨x,hx⟩ (fun _ b => next b)
  let u : ℕ → A := fun i => (v i).val
  have hs : StrictAnti u := strictAnti_nat_of_succ_lt fun i => hn (v i)
  let a := ⨅ n, u n
  have hm : Antitone (fun n => u n \ a) :=
    fun _ _ hij => sdiff_le_sdiff (hs.antitone hij) le_rfl
  have he : (⨅ n, u n \ a) = ⊥ := by
    have le : (⨅ n, u n \ a) ≤ a := iInf_mono fun i => sdiff_le
    exact (disjoint_sdiff_self_left.mono_left (iInf_le _ 0)).symm.eq_bot_of_ge le
  obtain ⟨n,hn'⟩ := ((h.2.2.2.2 _ hm he).eventually (gt_mem_nhds hr)).exists
  refine ⟨u n \ a, sdiff_le.trans (show u n ≤ u 0 from hs.antitone (Nat.zero_le n)), ?_, hn'⟩
  exact mt sdiff_eq_bot_iff.mp fun he' =>
    (hs (Nat.lt_succ_self n)).not_ge (he'.trans (iInf_le _ (n+1)))

private def seg (x : ℕ → A) : ℕ → ℕ → A
  | 0, _ => ⊥
  | k+1, i => x i ⊔ seg x k (i+1)

lemma tails (h : IsMaharamSubmeasure ρ) (x : ℕ → A)
    (fast : ∀ n, 4 * ρ (x (n+1)) < ρ (x n)) (i : ℕ) :
    ρ (⨆ k, x (i+k)) ≤ 2 * ρ (x i) := by
  have hm (j : ℕ) : Monotone (fun n => seg x n j) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing j with
    | zero => exact bot_le
    | succ k ih => exact sup_le_sup le_rfl (ih (j+1))
  have he (k j : ℕ) : x (j+k) ≤ seg x (k+1) j := by
    induction k generalizing j with
    | zero => exact le_sup_left
    | succ k ih =>
      rw [show j + (k+1) = j+1+k by omega]
      exact (ih (j+1)).trans le_sup_right
  apply le_trans (h.1 (iSup_le fun k => (he k i).trans (le_iSup (fun t => seg x t i) (k+1))))
  apply limit_bound h _ (hm i)
  intro n
  induction n generalizing i with
  | zero =>
    rw [seg,(h.2.2.1 _).mpr rfl]
    linarith [(h.2.1 (x i)).1]
  | succ k ih =>
    rw [seg]
    apply (h.2.2.2.1 _ _).trans
    linarith [ih (i+1),fast i,(h.2.1 (x i)).1]

/-- A countable list of positive elements has disjoint positive refinements. -/
theorem refine_list (h : IsMaharamSubmeasure ρ) (free : ∀ a : A, ¬ IsAtom a)
    (a : ℕ → A) (ha : ∀ i, a i ≠ ⊥) :
    ∃ v : ℕ → A, (∀ i, v i ≤ a i ∧ v i ≠ ⊥) ∧ Pairwise (fun i j => Disjoint (v i) (v j)) := by
  let P := {y : A // y ≠ ⊥}
  have step (i : ℕ) (v : P) :
      ∃ y : P, y.val ≤ a (i+1) ∧ 4 * ρ y.val < ρ v.val := by
    obtain ⟨z,hz,hz',hr⟩ := tiny h free (ha (i+1)) (div_pos (positive h v.property) (by norm_num : (0:ℝ)<4))
    exact ⟨⟨z,hz'⟩,hz,by change 4 * ρ z < _; linarith⟩
  choose next hn using step
  let u : ℕ → P := Nat.rec ⟨a 0,ha 0⟩ next
  let x : ℕ → A := fun i => (u i).val
  have fast (n : ℕ) : 4 * ρ (x (n+1)) < ρ (x n) := (hn n (u n)).2
  let t : ℕ → A := fun i => ⨆ k, x (i+1+k)
  let v : ℕ → A := fun i => x i \ t i
  have aux (i j : ℕ) (ij : i < j) : Disjoint (v i) (v j) := by
    have hj : x j ≤ t i := by
      have he := le_iSup (fun k => x (i+1+k)) (j-i-1)
      rwa [show i+1+(j-i-1) = j by omega] at he
    exact disjoint_sdiff_self_left.mono_right (sdiff_le.trans hj)
  refine ⟨v,fun i => ⟨sdiff_le.trans ?_,?_⟩,fun i j hij =>
    (lt_or_gt_of_ne hij).elim (aux i j) (fun hji => (aux j i hji).symm)⟩
  · cases i with
    | zero => exact le_rfl
    | succ i => exact (hn i (u i)).1
  · intro he
    have le : ρ (x i) ≤ 2 * ρ (x (i+1)) :=
      (h.1 (sdiff_eq_bot_iff.mp he)).trans (tails h x fast (i+1))
    linarith [fast i, (h.2.1 (x (i+1))).1]

/-- One element simultaneously splits every nonzero member of any countable family. -/
theorem split [Nontrivial A] (h : IsMaharamSubmeasure ρ) (free : ∀ a : A, ¬ IsAtom a)
    (S : Set A) (hS : S.Countable) :
    ∃ b : A, b ≠ ⊥ ∧ ∀ a ∈ S, a ≠ ⊥ → ¬ a ≤ b ∧ ¬ a ≤ bᶜ := by
  obtain ⟨u,hu⟩ := ((hS.mono (show S \ {⊥} ⊆ S from fun _ hx => hx.1)).insert (⊤ : A)).exists_eq_range (Set.insert_nonempty _ _)
  have nz (i : ℕ) : u i ≠ ⊥ := by
    have hi : u i ∈ insert (⊤ : A) (S \ {⊥}) := hu.symm ▸ Set.mem_range_self i
    rcases hi with hi|hi
    · rw [hi]; exact top_ne_bot
    · exact hi.2
  obtain ⟨v,hv,hd⟩ := refine_list h free (fun i => u (i/2)) (fun i => nz _)
  let b := ⨆ i, v (2*i)
  have left (i : ℕ) : v (2*i) ≤ b := le_iSup (fun i => v (2*i)) i
  have right (i : ℕ) : Disjoint (v (2*i+1)) b := by
    rw [disjoint_iff,show b = ⨆ j, v (2*j) from rfl,inf_iSup_eq]
    exact bot_unique (iSup_le fun j => disjoint_iff_inf_le.mp (hd (by omega : 2*i+1 ≠ 2*j)))
  refine ⟨b,fun he => (hv 0).2 (bot_unique ((left 0).trans he.le)),?_⟩
  intro a ha ha'
  obtain ⟨i,rfl⟩ := (show a ∈ Set.range u from by rw [← hu]; exact Set.mem_insert_of_mem _ ⟨ha,ha'⟩)
  have hl : v (2*i) ≤ u i := by simpa using (hv (2*i)).1
  have hr : v (2*i+1) ≤ u i := by
    simpa only [show (2*i+1)/2 = i by omega] using (hv (2*i+1)).1
  exact ⟨fun hab => (hv _).2 ((right i).symm.eq_bot_of_ge (hr.trans hab)),
    fun hab => (hv _).2 (bot_unique ((le_inf (left i) (hl.trans hab)).trans inf_compl_eq_bot.le))⟩

end Broad

end

section

/-! # Countable meets and the first uncountable ordinal -/

open Cardinal Ordinal

namespace Broad

abbrev Stage := (ω₁ : Ordinal.{0}).ToType

lemma size_stage : #Stage = ℵ₁ := by
  rw [mk_toType,card_omega]

instance stage_uncountable : Uncountable Stage := aleph0_lt_mk_iff.mp (aleph_one_le_iff.mp size_stage.ge)

theorem before (i : Stage) : (Set.Iio i).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff,← Ordinal.card_type (@LT.lt (Set.Iio i) _),← not_le,
    ← Cardinal.ord_le,Cardinal.ord_aleph,Ordinal.type_Iio_lt]
  exact (typein_lt_self i).not_ge

theorem through (i : Stage) : (Set.Iic i).Countable := by
  exact ((before i).insert i).mono fun j hj => (eq_or_lt_of_le hj).imp_right id

/-- The continuum hypothesis supplies a schedule of all countable tests. -/
theorem schedule (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ e : Stage → ℕ → Stage, Function.Surjective e := by
  have eq : #Stage = #(ℕ → Stage) := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,size_stage,mk_nat,← ch,continuum_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  exact ⟨e,e.surjective⟩

variable {A : Type*} [CompleteBooleanAlgebra A]

/-- The successive losses of a well-ordered infimum are disjoint. -/
theorem thin (ccc : ∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    {I : Type*} (f : I → A) :
    ∃ S : Set I, S.Countable ∧ (⨅ i ∈ S, f i) = ⨅ i, f i := by
  let d (i : I) := (⨅ j, ⨅ _ : WellOrderingRel j i, f j) \ f i
  let S := {i | d i ≠ ⊥}
  have dis (i j : I) (h : WellOrderingRel i j) : Disjoint (d i) (d j) :=
    disjoint_sdiff_self_left.mono_right (sdiff_le.trans (iInf₂_le i h))
  have pw : Pairwise (fun i j => Disjoint (d i) (d j)) := by
    intro i j hij
    rcases trichotomous_of WellOrderingRel i j with h|h|h
    · exact dis i j h
    · exact (hij h).elim
    · exact (dis j i h).symm
  have inj : Set.InjOn d S := by
    intro i hi j _ he
    by_contra ne
    exact (pw ne).ne hi he
  have cnt : (d '' S).Countable := by
    apply ccc
    · rintro ⟨i,hi,he⟩
      exact hi he
    · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ ne
      exact pw (ne ∘ congrArg d)
  refine ⟨S,(Set.mapsTo_image _ _).countable_of_injOn inj cnt,le_antisymm (le_iInf fun i => ?_) ?_⟩
  · induction i using (show WellFounded (@WellOrderingRel I) from IsWellFounded.wf).induction with
    | h i ih =>
      by_cases hi : i ∈ S
      · exact iInf₂_le i hi
      have he : d i = ⊥ := by simpa [S] using hi
      exact le_trans (le_iInf₂ fun j hj => ih j hj) (sdiff_eq_bot_iff.mp he)
  · exact le_iInf₂ fun i _ => iInf_le f i

theorem thin_seq (ccc : ∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    {I : Type*} [Nonempty I] (f : I → A) :
    ∃ u : ℕ → I, (⨅ j, f (u j)) = ⨅ i, f i := by
  obtain ⟨S,hs,he⟩ := thin ccc f
  let i := Classical.arbitrary I
  obtain ⟨u,hu⟩ := (hs.insert i).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨u,le_antisymm ?_ (le_iInf fun j => iInf_le f (u j))⟩
  rw [← he]
  apply le_iInf₂
  intro j hj
  obtain ⟨k,rfl⟩ := (show j ∈ Set.range u by rw [← hu]; exact Set.mem_insert_of_mem _ hj)
  exact iInf_le _ k

end Broad

end

section

/-! # Broad sets under the continuum hypothesis

Schedule countable tests instead of enumerating the elements of the algebra.
This handles arbitrarily large algebras.
-/

open OMA.S_mo_497795 Cardinal

namespace Broad

variable {A : Type*} [CompleteBooleanAlgebra A] {ρ : A → ℝ}

def side (p : Bool) (a : A) := if p then aᶜ else a

theorem build [Nontrivial A] (h : IsMaharamSubmeasure ρ) (free : ∀ a : A, ¬ IsAtom a)
    (e : Stage → ℕ → Stage) :
    ∃ b : Stage → A, Function.Injective b ∧ (∀ i, b i ≠ ⊥) ∧
      ∀ i j, j < i → (∀ n, e j n < i) → ∀ p,
        (⨅ n, side p (b (e j n))) ≠ ⊥ →
          ¬ (⨅ n, side p (b (e j n))) ≤ side p (b i) := by
  classical
  let past (i : Stage) (v : ∀ j, j < i → A) (j : Stage) := if hj : j < i then v j hj else ⊥
  let test (i : Stage) (v : ∀ j, j < i → A) (p : Bool) (j : Stage) :=
    ⨅ n, side p (past i v (e j n))
  let S (i : Stage) (v : ∀ j, j < i → A) :=
    past i v '' Set.Iio i ∪ ⋃ p : Bool, test i v p '' Set.Iio i
  have cnt (i v) : (S i v).Countable :=
    ((before i).image _).union (Set.countable_iUnion fun _ => (before i).image _)
  choose F hf using fun i v => split h free _ (cnt i v)
  let b := wellFounded_lt.fix (C := fun _ => A) F
  have step (i : Stage) : b i ≠ ⊥ ∧ ∀ a ∈ S i (fun j _ => b j), a ≠ ⊥ →
      ¬ a ≤ b i ∧ ¬ a ≤ (b i)ᶜ := by
    rw [show b i = F i (fun j _ => b j) from wellFounded_lt.fix_eq F i]
    exact hf _ _
  have ne (i j : Stage) (hij : i < j) : b i ≠ b j := by
    have mem : b i ∈ S j (fun k _ => b k) :=
      Or.inl ⟨i,hij,by simp [past,hij]⟩
    exact ne_of_not_le ((step j).2 (b i) mem (step i).1).1
  refine ⟨b,fun i j hij => le_antisymm (not_lt.mp fun l => ne j i l hij.symm)
    (not_lt.mp fun l => ne i j l hij),fun i => (step i).1,?_⟩
  intro i j hj he p hne
  have hm : (⨅ n, side p (b (e j n))) ∈ S i (fun k _ => b k) := by
    refine Or.inr (Set.mem_iUnion.mpr ⟨p,j,hj,?_⟩)
    simp only [test,past,dif_pos (he _)]
  have hs := (step i).2 _ hm hne
  cases p
  · exact hs.1
  · exact hs.2

omit [CompleteBooleanAlgebra A] in
lemma big {S : Set A} : ℵ₁ ≤ #S ↔ ¬ S.Countable := by
  rw [aleph_one_le_iff, ← le_aleph0_iff_set_countable, not_le]

theorem hit (e : Stage → ℕ → Stage) (sur : Function.Surjective e)
    (ccc : ∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    (v : Stage → A)
    (hs : ∀ i j, j < i → (∀ n, e j n < i) →
      (⨅ n, v (e j n)) ≠ ⊥ → ¬ (⨅ n, v (e j n)) ≤ v i)
    (I : Set Stage) (hn : ¬ I.Countable)
    (a : A) (ha : ∀ i ∈ I, a ≤ v i) : a = ⊥ := by
  have : Nonempty I := Set.nonempty_coe_sort.mpr (by
    by_contra he
    exact hn ((Set.not_nonempty_iff_eq_empty.mp he).symm ▸ Set.countable_empty))
  obtain ⟨u,hu⟩ := thin_seq ccc (fun i : I => v i)
  obtain ⟨j,hj⟩ := sur (fun n => (u n).val)
  have H : (⨅ n, v (e j n)) = (⨅ i : I, v i) := by rw [hj]; exact hu
  let T := Set.Iic j ∪ ⋃ n, Set.Iic (e j n)
  have ht : T.Countable := (through _).union (Set.countable_iUnion fun _ => through _)
  obtain ⟨i,hi,ho⟩ := Set.not_subset.mp (show ¬ I ⊆ T from fun h => hn (ht.mono h))
  have hi' : j < i := not_le.mp fun he => ho (Or.inl he)
  have he (n : ℕ) : e j n < i := not_le.mp fun hz => ho (Or.inr (Set.mem_iUnion.mpr ⟨n,hz⟩))
  have hb : (⨅ n, v (e j n)) = ⊥ := by
    by_contra hn'
    exact hs i j hi' he hn' (H.le.trans (iInf_le (fun k : I => v k) ⟨i,hi⟩))
  exact bot_unique ((le_iInf fun i : I => ha i i.property).trans (H.ge.trans hb.le))

theorem underCH (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    OMA.S_mo_497795.Assertion := by
  intro A _ ρ ccc h free nt
  obtain ⟨e,sur⟩ := schedule ch
  obtain ⟨b,inj,nz,hs⟩ := build h free e
  choose a ha using fun n : ℕ => tiny h free top_ne_bot (by positivity : (0:ℝ) < 1 / (n + 1 : ℝ))
  let B := Set.range b ∪ Set.range a
  have major (S : Set A) (sub : S ⊆ B) (bigS : ℵ₁ ≤ #S) : sInf S = ⊥ ∧ sSup S = ⊤ := by
    let I := b ⁻¹' S
    have hu : ¬ I.Countable := by
      intro hi
      apply big.mp bigS
      apply ((hi.image b).union (Set.countable_range a)).mono
      intro x hx
      rcases sub hx with ⟨j,rfl⟩|hm
      · exact Or.inl ⟨j,hx,rfl⟩
      · exact Or.inr hm
    have get (p : Bool) := hit e sur ccc (fun i => side p (b i))
      (fun i j hij he => hs i j hij he p) I hu
    refine ⟨get false _ (fun _ hi => sInf_le hi),?_⟩
    have hd : (sSup S)ᶜ = ⊥ := get true _ (fun i hi => compl_le_compl (le_sSup hi))
    simpa using congrArg Compl.compl hd
  have size : ℵ₁ ≤ #B := by
    apply big.mpr
    intro hb
    exact Set.not_countable_univ ((hb.preimage inj).mono (fun i _ => Or.inl (Set.mem_range_self i)))
  refine ⟨B,size,?_,?_,fun S sub hS => ⟨(major S sub hS).1,
    (major S sub hS).2.trans (major B (Set.Subset.refl _) size).2.symm⟩⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact nz i hi
    · exact (ha i).2.1 hi
  · intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    exact ⟨a n,Or.inr (Set.mem_range_self _),lt_trans (ha n).2.2 hn⟩

end Broad

end

section

/-! # Under MA for aleph-one dense sets, no separable example works

Every uncountable positive family contains an uncountable subfamily with
a nonzero common lower bound. The order used for MA keeps a uniform margin.
-/

open Cardinal Filter Topology OMA.S_mo_497795

namespace Broad

/-- The standard forcing axiom for at most aleph-one dense sets.
Smaller conditions are stronger. Compare the statement of MO 506354. -/
def MAone : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P],
    (∀ S : Set P, S.Pairwise (fun p q => ¬ ∃ z : P, z ≤ p ∧ z ≤ q) → S.Countable) →
    ∀ (I : Type), #I ≤ ℵ₁ → ∀ D : I → Set P,
      (∀ i p, ∃ q ∈ D i, q ≤ p) →
      ∃ G : Set P, G.Nonempty ∧ IsUpperSet G ∧
        (∀ p ∈ G, ∀ q ∈ G, ∃ z ∈ G, z ≤ p ∧ z ≤ q) ∧
        ∀ i, (G ∩ D i).Nonempty

/-- Countable covers by small sets, written as assignments of labels. -/
def SmallMesh {A : Type*} [CompleteBooleanAlgebra A] (ρ : A → ℝ) : Prop :=
  ∃ key : ℕ → A → ℕ, ∀ (n : ℕ) (a b : A),
    key n a = key n b → ρ (a \ b) < 1 / ((n : ℝ) + 1)

theorem condensation (u : ℕ → Stage → ℕ) :
    ∃ i, ∀ n, ¬ {j | u n j = u n i}.Countable := by
  by_contra! bad
  choose f hf using bad
  let C := fun p : ℕ × ℕ => {j | (f j, u (f j) j) = p}
  have hc (p : ℕ × ℕ) : (C p).Countable := by
    rcases Set.eq_empty_or_nonempty (C p) with he|⟨i,hi⟩
    · rw [he]; exact Set.countable_empty
    apply (hf i).mono
    intro j hj
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (show (f j,u (f j) j) = (f i,u (f i) i)
      from (show (f j,u (f j) j) = p from hj).trans (Eq.symm hi))
    exact show u (f i) j = _ by rwa [eq₁] at eq₂
  exact Set.not_countable_univ ((Set.countable_iUnion hc).mono fun i _ =>
    Set.mem_iUnion.mpr ⟨(f i,u (f i) i),rfl⟩)

lemma unbounded {s : Set Stage} (h : ¬ s.Countable) (i : Stage) : ∃ j ∈ s, i < j := by
  by_contra! he
  exact h ((through i).mono fun j hj => he j hj)

lemma cofinal_uncountable {s : Set Stage} (h : ∀ i, ∃ j ∈ s, i < j) : ¬ s.Countable := by
  intro hc
  have H := hc.biUnion fun i _ => through i
  apply Set.not_countable_univ (α := Stage)
  apply H.mono
  intro i _
  obtain ⟨j,hj,ij⟩ := h i
  exact Set.mem_biUnion hj (show i ∈ Set.Iic j from ij.le)

variable {A : Type} [CompleteBooleanAlgebra A] {ρ : A → ℝ}

lemma drop_bound (h : IsMaharamSubmeasure ρ) (x y : A) :
    ρ x ≤ ρ (x ⊓ y) + ρ (x \ y) := by
  apply le_trans _ (h.2.2.2.1 _ _)
  apply h.1
  rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top,inf_top_eq]

/-- A uniform positive threshold persists as nonvanishing at a directed meet. -/
theorem directed_bound (h : IsMaharamSubmeasure ρ)
    (ccc : ∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    {P : Type} [Nonempty P] (f : P → A)
    (hd : ∀ p q, ∃ z, f z ≤ f p ∧ f z ≤ f q)
    {r : ℝ} (hr : 0 < r) (hs : ∀ p, r < ρ (f p)) :
    (⨅ p, f p) ≠ ⊥ := by
  intro bot
  obtain ⟨u,hu⟩ := thin_seq ccc f
  choose meet hm using hd
  let a : ℕ → P := Nat.rec (u 0) (fun n p => meet p (u (n+1)))
  have ha : Antitone (fun n => f (a n)) :=
    antitone_nat_of_succ_le fun n => (hm (a n) (u (n+1))).1
  have hb : (⨅ n, f (a n)) = ⊥ := by
    apply bot_unique
    rw [← bot, ← hu]
    apply iInf_mono
    intro i
    cases i with
    | zero => exact le_rfl
    | succ n => exact (hm (a n) (u (n+1))).2
  obtain ⟨n,hn⟩ := ((h.2.2.2.2 _ ha hb).eventually (gt_mem_nhds hr)).exists
  exact (hs (a n)).not_ge hn.le

theorem lower_bound (ma : MAone) (h : IsMaharamSubmeasure ρ)
    (ccc : ∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    (mesh : SmallMesh ρ) (b : Stage → A) (hb : ∀ i, b i ≠ ⊥) :
    ∃ x : A, x ≠ ⊥ ∧ ¬ {j | x ≤ b j}.Countable := by
  classical
  obtain ⟨key,hk⟩ := mesh
  obtain ⟨i,hi⟩ := condensation fun n j => key n (b j)
  let r := ρ (b i) / 2
  have hr : 0 < r := half_pos (positive h (hb i))
  let P := {x : A // x ≤ b i ∧ r < ρ x}
  have : Nonempty P := ⟨⟨b i,le_rfl,half_lt_self (positive h (hb i))⟩⟩
  choose n hn using fun x : P => exists_nat_one_div_lt (sub_pos.mpr x.property.2)
  have cc (S : Set P) (hs : S.Pairwise (fun p q => ¬ ∃ z : P, z ≤ p ∧ z ≤ q)) :
      S.Countable := by
    let code (p : P) := (n p,key (n p) p.val)
    apply (Set.mapsTo_univ code S).countable_of_injOn _ Set.countable_univ
    intro p hp q hq he
    by_contra ne
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj he
    rw [← eq₁] at eq₂
    have hy := (hk _ _ _ eq₂).trans (hn p)
    have lt : r < ρ (p.val ⊓ q.val) := by linarith [drop_bound h p.val q.val]
    exact hs hp hq ne ⟨⟨_,inf_le_left.trans p.property.1,lt⟩,inf_le_left,inf_le_right⟩
  let D := fun t : Stage => {q : P | ∃ j, t < j ∧ q.val ≤ b j}
  have dense (t : Stage) (p : P) : ∃ q ∈ D t, q ≤ p := by
    obtain ⟨j,hj,tj⟩ := unbounded (hi (n p)) t
    have hy := (h.1 (sdiff_le_sdiff_right (c := b j) p.property.1)).trans_lt
      ((hk (n p) (b i) (b j) (Eq.symm hj)).trans (hn p))
    have lt : r < ρ (p.val ⊓ b j) := by linarith [drop_bound h p.val (b j)]
    exact ⟨⟨_,inf_le_left.trans p.property.1,lt⟩,⟨j,tj,inf_le_right⟩,inf_le_left⟩
  obtain ⟨G,ng,_,hd,hg⟩ := ma P cc Stage size_stage.le D dense
  have : Nonempty G := ng.to_subtype
  let f := fun p : G => p.val.val
  have dir (p q : G) : ∃ z, f z ≤ f p ∧ f z ≤ f q := by
    obtain ⟨z,hz,l,r⟩ := hd _ p.property _ q.property
    exact ⟨⟨z,hz⟩,l,r⟩
  refine ⟨_,directed_bound h ccc f dir hr (fun p => p.val.property.2),cofinal_uncountable ?_⟩
  intro t
  obtain ⟨q,hq,j,tj,hj⟩ := hg t
  exact ⟨j,(iInf_le f ⟨q,hq⟩).trans hj,tj⟩

theorem no_broad (ma : MAone) (h : IsMaharamSubmeasure ρ)
    (ccc : ∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    (mesh : SmallMesh ρ) (B : Set A) (hc : ℵ₁ ≤ #B) (hn : ⊥ ∉ B) :
    ∃ S : Set A, S ⊆ B ∧ ℵ₁ ≤ #S ∧ sInf S ≠ ⊥ := by
  obtain ⟨e⟩ := (Cardinal.le_def Stage B).mp (size_stage.le.trans hc)
  let b := fun i => (e i).val
  have inj : Function.Injective b := Subtype.val_injective.comp e.injective
  obtain ⟨x,hx,hu⟩ := lower_bound ma h ccc mesh b (fun i he => hn (he ▸ (e i).property))
  let S := {y ∈ B | x ≤ y}
  refine ⟨S,fun _ h => h.1,aleph_one_le_iff.mpr (lt_of_not_ge ?_),?_⟩
  · intro hc'
    have cnt : S.Countable := le_aleph0_iff_set_countable.mp hc'
    apply hu
    apply (cnt.preimage inj).mono
    exact fun j hj => (show b j ∈ S from ⟨(e j).property,hj⟩)
  · intro he
    exact hx (bot_unique ((le_sInf fun _ hy => hy.2).trans he.le))

end Broad

end

section

/-! # The Boolean algebra of measurable events modulo null sets

The underlying ordered type is the subset of germs admitting measurable
representatives. Arbitrary joins exist by the countable essential union lemma.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Broad.Lebesgue

noncomputable section

def m : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure m := by
  constructor
  simp [m, Real.volume_Icc]

structure Event where
  val : Germ (ae m) Prop
  good : ∃ s : Set ℝ, MeasurableSet s ∧ Germ.ofFun (l := ae m) s = val

theorem inj : Function.Injective Event.val := by
  rintro ⟨v,p⟩ ⟨w,q⟩ h
  cases h
  rfl

instance : PartialOrder Event := PartialOrder.lift Event.val inj

def evt (s : Set ℝ) (h : MeasurableSet s) : Event := ⟨Germ.ofFun s,s,h,rfl⟩
def rep (x : Event) : Set ℝ := x.good.choose
theorem meas (x : Event) : MeasurableSet (rep x) := x.good.choose_spec.1
theorem canonical (x : Event) : evt (rep x) (meas x) = x := inj x.good.choose_spec.2

variable {s t : Set ℝ} {hs : MeasurableSet s} {ht : MeasurableSet t}

theorem evt_le : evt s hs ≤ evt t ht ↔ s ≤ᵐ[m] t := Iff.rfl

theorem evt_eq : evt s hs = evt t ht ↔ s =ᵐ[m] t :=
  inj.eq_iff.symm.trans Germ.coe_eq

theorem rep_evt (s : Set ℝ) (hs : MeasurableSet s) : rep (evt s hs) =ᵐ[m] s :=
  evt_eq.mp (canonical _)

theorem le_rep {x y : Event} : x ≤ y ↔ rep x ≤ᵐ[m] rep y := by
  rw [← evt_le (hs := meas x) (ht := meas y),canonical,canonical]

theorem lub (S : Set Event) : ∃ x, IsLUB S x := by
  have hm : ∀ s ∈ rep '' S, MeasurableSet s := by
    rintro _ ⟨x,_,rfl⟩
    exact meas _
  obtain ⟨D,hD,cnt,cov⟩ := m.exists_ae_subset_biUnion_countable hm
  let U := ⋃₀ D
  have mu : MeasurableSet U := MeasurableSet.sUnion cnt fun t ht => hm t (hD ht)
  refine ⟨evt U mu,?_,?_⟩
  · intro x hx
    rw [← canonical x]
    exact evt_le.mpr (cov (rep x) (mem_image_of_mem _ hx))
  · intro y hy
    have : Countable D := cnt.to_subtype
    have ht : ∀ᵐ z ∂m, ∀ t : D, z ∈ t.val → z ∈ rep y := by
      apply ae_all_iff.mpr
      intro t
      obtain ⟨x,hx,he⟩ := hD t.property
      rw [← he]
      exact le_rep.mp (hy hx)
    rw [← canonical y]
    apply evt_le.mpr
    filter_upwards [ht] with z hz
    rintro ⟨t,ht,hz'⟩
    exact hz ⟨t,ht⟩ hz'

instance : SupSet Event := ⟨fun s => (lub s).choose⟩
instance instComplete : CompleteLattice Event :=
  completeLatticeOfSup Event (fun s => (lub s).choose_spec)

theorem evt_union : evt (s ∪ t) (hs.union ht) = evt s hs ⊔ evt t ht := by
  apply le_antisymm
  · have L := le_rep.mp (show evt s hs ≤ evt s hs ⊔ evt t ht from le_sup_left)
    have R := le_rep.mp (show evt t ht ≤ evt s hs ⊔ evt t ht from le_sup_right)
    rw [le_rep]
    filter_upwards [L,R,rep_evt s hs,rep_evt t ht,rep_evt (s ∪ t) (hs.union ht)]
      with z l r hs' ht' hu
    rw [hs'] at l
    rw [ht'] at r
    rw [hu]
    exact fun h => Or.elim h l r
  · exact sup_le (evt_le.mpr (Eventually.of_forall fun _ h => Or.inl h))
      (evt_le.mpr (Eventually.of_forall fun _ h => Or.inr h))

theorem evt_inter : evt (s ∩ t) (hs.inter ht) = evt s hs ⊓ evt t ht := by
  apply le_antisymm
  · exact le_inf (evt_le.mpr (Eventually.of_forall fun _ h => h.1))
      (evt_le.mpr (Eventually.of_forall fun _ h => h.2))
  · have L := le_rep.mp (show evt s hs ⊓ evt t ht ≤ evt s hs from inf_le_left)
    have R := le_rep.mp (show evt s hs ⊓ evt t ht ≤ evt t ht from inf_le_right)
    rw [le_rep]
    filter_upwards [L,R,rep_evt s hs,rep_evt t ht,rep_evt (s ∩ t) (hs.inter ht)]
      with z l r hs' ht' hu
    rw [hs'] at l
    rw [ht'] at r
    rw [hu]
    exact fun h => ⟨l h,r h⟩

lemma bottom : evt ∅ MeasurableSet.empty = ⊥ := by
  apply bot_unique
  rw [← canonical ⊥]
  exact evt_le.mpr (Eventually.of_forall fun _ h => False.elim h)

lemma top : evt univ MeasurableSet.univ = ⊤ := by
  apply top_unique
  rw [← canonical ⊤]
  exact evt_le.mpr (Eventually.of_forall fun _ _ => trivial)

instance : Compl Event := ⟨fun x => evt (rep x)ᶜ (meas x).compl⟩

lemma evt_compl : evt sᶜ hs.compl = (evt s hs)ᶜ := by
  apply evt_eq.mpr
  filter_upwards [rep_evt s hs] with z hz
  exact propext (not_congr (Iff.of_eq hz.symm))

instance : CompleteBooleanAlgebra Event where
  __ := instComplete
  compl := Compl.compl
  le_sup_inf x y z := by
    rw [← canonical x, ← canonical y, ← canonical z]
    rw [← evt_union,← evt_union,← evt_inter,← evt_inter,← evt_union]
    apply evt_le.mpr
    exact Eventually.of_forall fun a ha => (Set.union_inter_distrib_left _ _ _).symm.subset ha
  inf_compl_le_bot x := by
    rw [← canonical x, ← evt_compl, ← evt_inter, ← bottom]
    apply evt_le.mpr
    exact Eventually.of_forall fun _ h => h.2 h.1
  top_le_sup_compl x := by
    rw [← canonical x, ← evt_compl, ← evt_union, ← top]
    apply evt_le.mpr
    exact Eventually.of_forall fun _ _ => Classical.em _

theorem evt_diff : evt (s \ t) (hs.diff ht) = evt s hs \ evt t ht := by
  change _ = evt s hs ⊓ (evt t ht)ᶜ
  rw [← evt_compl,← evt_inter]
  rfl

end

end Broad.Lebesgue

end

section

/-! # A concrete negative answer under Martin's axiom for aleph-one dense sets -/

open Cardinal MeasureTheory Filter Set OMA.S_mo_497795
open scoped ENNReal symmDiff

namespace Broad.Lebesgue

noncomputable section

def mass (x : Event) : ℝ := m.real (rep x)

theorem value {s : Set ℝ} {hs : MeasurableSet s} : mass (evt s hs) = m.real s :=
  measureReal_congr (rep_evt _ _)

theorem mono : Monotone mass := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (le_rep.mp h))

theorem zero (x : Event) : mass x = 0 ↔ x = ⊥ := by
  change m.real (rep x) = 0 ↔ _
  rw [measureReal_eq_zero_iff,← ae_eq_empty,← evt_eq (hs := meas x) (ht := MeasurableSet.empty),
    canonical, bottom]

theorem one : mass ⊤ = 1 := by
  rw [← top,value,measureReal_def,measure_univ,ENNReal.toReal_one]

instance : Nontrivial Event := by
  refine ⟨⊤,⊥,fun h => ?_⟩
  have h0 := (zero ⊤).mpr h
  rw [one] at h0
  exact one_ne_zero h0

/-- Replace a decreasing sequence mod null by actually nested representatives. -/
theorem continuous_zero (x : ℕ → Event) (hm : Antitone x) (hz : (⨅ i, x i) = ⊥) :
    Tendsto (fun i => mass (x i)) atTop (nhds 0) := by
  let t := fun i : ℕ => ⋂ j : Set.Iic i, rep (x j)
  have ht (i : ℕ) : MeasurableSet (t i) := MeasurableSet.iInter fun _ => meas _
  have hm' : Antitone t := by
    intro i j ij z hz
    exact mem_iInter.mpr fun k => mem_iInter.mp hz ⟨k.val,k.property.trans ij⟩
  have he (i : ℕ) : evt (t i) (ht i) = x i := by
    apply le_antisymm
    · apply le_trans _ (canonical (x i)).le
      apply evt_le.mpr
      exact Eventually.of_forall fun _ h => mem_iInter.mp h ⟨i,Set.mem_Iic.mpr le_rfl⟩
    · apply le_trans (canonical (x i)).ge
      apply evt_le.mpr
      have ha : ∀ᵐ z ∂m, ∀ j : Set.Iic i, z ∈ rep (x i) → z ∈ rep (x j) :=
        ae_all_iff.mpr fun j => le_rep.mp (hm j.property)
      filter_upwards [ha] with z h
      exact fun hz => mem_iInter.mpr fun j => h j hz
  have h0 : m (⋂ i, t i) = 0 := by
    rw [← measureReal_eq_zero_iff,← value (hs := MeasurableSet.iInter ht),zero]
    apply bot_unique
    rw [← hz]
    apply le_iInf
    intro i
    apply le_trans _ (he i).le
    exact evt_le.mpr (Eventually.of_forall fun _ h => mem_iInter.mp h i)
  have hl := tendsto_measure_iInter_atTop (μ := m)
    (fun i => (ht i).nullMeasurableSet) hm' ⟨0,measure_ne_top _ _⟩
  rw [h0] at hl
  have final := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp hl
  rw [ENNReal.toReal_zero] at final
  apply final.congr'
  exact Eventually.of_forall fun i => (value (hs := ht i)).symm.trans (congrArg mass (he i))

theorem valid : IsMaharamSubmeasure mass := by
  refine ⟨mono,fun a => ⟨measureReal_nonneg,(mono le_top).trans one.le⟩,zero,?_,continuous_zero⟩
  intro a b
  rw [← canonical a,← canonical b,← evt_union,value,value,value]
  exact measureReal_union_le _ _

/-- Every nonzero event meets one of countably many sufficiently small intervals. -/
theorem atomless (x : Event) : ¬ IsAtom x := by
  intro hx
  let r := mass x / 4
  have h := positive valid hx.1
  have hr : 0 < r := by unfold r; positivity
  let t := fun q : ℚ => Metric.ball (q : ℝ) r
  let b := fun q => evt (t q) Metric.isOpen_ball.measurableSet
  have lt (q : ℚ) : mass (b q) < mass x := by
    have hle : m (t q) ≤ volume (t q) := Measure.restrict_le_self _
    unfold b
    rw [value,measureReal_def]
    apply ENNReal.toReal_lt_of_lt_ofReal
    apply lt_of_le_of_lt hle
    rw [show t q = Metric.ball (q : ℝ) r from rfl,Real.volume_ball]
    exact (ENNReal.ofReal_lt_ofReal_iff h).mpr (by unfold r; linarith)
  have hb (q : ℚ) : x ≤ (b q)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff]
    apply hx.2
    exact lt_of_le_not_ge inf_le_left (fun hq => (lt q).not_ge (mono (hq.trans inf_le_right)))
  have ha : ∀ᵐ z ∂m, ∀ q : ℚ, z ∈ rep x → z ∈ (t q)ᶜ := by
    apply ae_all_iff.mpr
    intro q
    have he := hb q
    unfold b at he
    rw [← evt_compl] at he
    exact evt_le.mp ((canonical x).le.trans he)
  apply hx.1
  apply bot_unique
  rw [← bottom]
  apply le_trans (canonical x).ge
  apply evt_le.mpr
  filter_upwards [ha] with z hz
  intro h
  obtain ⟨q,hq⟩ := exists_rat_near z hr
  exact hz q h (by simpa [t,Metric.mem_ball,Real.dist_eq] using hq)

/-- A countable measure-dense family supplies labels of arbitrarily small mesh. -/
theorem mesh : SmallMesh mass := by
  obtain ⟨D,cnt,hd⟩ := exists_countable_measureDense m
  obtain ⟨f,hf⟩ := cnt.exists_eq_range hd.nonempty
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have pick (n : ℕ) (a : Event) : ∃ i, m.real (rep a ∆ f i) < r n / 2 := by
    obtain ⟨u,hu,he⟩ := hd.approx (rep a) (meas a) (measure_ne_top _ _) (r n / 2)
      (by unfold r; positivity)
    rw [hf] at hu
    obtain ⟨i,rfl⟩ := hu
    exact ⟨i,ENNReal.toReal_lt_of_lt_ofReal he⟩
  choose key hk using pick
  refine ⟨key,?_⟩
  intro n a b he
  have sub : rep a \ rep b ⊆ (rep a ∆ f (key n a)) ∪ (rep b ∆ f (key n b)) := by
    intro x hx
    rw [he]
    by_cases hy : x ∈ f (key n b)
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hy,hx.2⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hx.1,hy⟩))
  rw [← canonical a,← canonical b,← evt_diff,value]
  apply lt_of_le_of_lt ((measureReal_mono (μ := m) sub).trans (measureReal_union_le _ _))
  change _ < r n
  linarith [hk n a,hk n b]

theorem ccc (S : Set Event) (hn : ⊥ ∉ S) (hd : S.PairwiseDisjoint id) : S.Countable := by
  classical
  obtain ⟨key,hk⟩ := mesh
  have pos (x : S) : 0 < mass x.val := positive valid (fun he => hn (he ▸ x.property))
  choose n hs using fun x => exists_nat_one_div_lt (pos x)
  let code (p : S) := (n p,key (n p) p.val)
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := code)
  intro p q he
  by_contra ne
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj he
  rw [← eq₁] at eq₂
  have le : p.val ≤ p.val \ q.val :=
    le_sdiff.mpr ⟨le_rfl,hd p.property q.property (fun h => ne (Subtype.ext h))⟩
  exact (hs p).not_ge ((mono le).trans (hk _ _ _ eq₂).le)

end
end Broad.Lebesgue

namespace Broad

/-- For the small universe, the exact proposed assertion fails under MA(aleph-one). -/
theorem underMA (ma : MAone) : ¬ (OMA.S_mo_497795.Assertion.{0}) := by
  intro H
  obtain ⟨B,hc,hn,_,hB⟩ := H Lebesgue.Event Lebesgue.mass Lebesgue.ccc
    Lebesgue.valid Lebesgue.atomless inferInstance
  obtain ⟨S,sub,hS,h⟩ := no_broad ma Lebesgue.valid Lebesgue.ccc Lebesgue.mesh B hc hn
  exact h (hB S sub hS).1

end Broad

end
