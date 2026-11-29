import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Dyadic contributions from odd components outside the even-exponent seed. -/

namespace LeftToSolve.Erdos1052

open OMA.R_Erdos1052_erdos_1052_R2
open Finset

private theorem seed_mod_four {a p : ℕ} (ha : Even a) (hp : p.Prime)
    (hp2 : p ≠ 2) (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  obtain ⟨b, rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  have hz : ((2 ^ (b + b) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  have h3 : p % 4 ≠ 3 :=
    ZMod.exists_sq_eq_neg_one_iff.mp ⟨2 ^ b, by linear_combination -hz⟩
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  omega

private theorem weight_one {p e : ℕ} (hp : p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hm : p ≡ 1 [MOD 4] := hp
  have hpow : p ^ e % 4 = 1 := by simpa [Nat.ModEq] using hm.pow e
  have hne : 1 + p ^ e ≠ 0 := by omega
  have lo := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp
    (show 2 ∣ 1 + p ^ e by omega)
  have hi : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro h
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h
    norm_num at this
    omega
  omega

private theorem odd_ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hn2 : 2 ∈ n.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hnpos.ne').mpr ha, hnpos.ne'⟩
  have hval := congrArg (fun m : ℕ => m.factorization 2) hsum
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    ← Finset.add_sum_erase _ _ hn2] at hval
  have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self _ ha.ne'
  have h0 := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ 2 ∣ 1 + 2 ^ n.factorization 2 by omega)
  omega

theorem even_exponent_outside_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < n.factorization 2) (heven : Even (n.factorization 2)) :
    let a := n.factorization 2
    a + 2 ≤ 2 * ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ a + 1),
      (1 + p ^ n.factorization p).factorization 2 := by
  intro a
  let P := n.primeFactors.erase 2
  let z := 2 ^ a + 1
  let S := P.filter (fun p => p ∣ z)
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have spec {p} (hp : p ∈ S) : p.Prime ∧ p % 4 = 1 ∧ p ∈ z.primeFactors := by
    obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpP
    have hprime := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hprime, seed_mod_four heven hprime hp2 hd,
      Nat.mem_primeFactors.mpr ⟨hprime, hd, by dsimp [z]; positivity⟩⟩
  have hsize : 4 ^ S.card ≤ z := calc
    4 ^ S.card = ∏ _p ∈ S, 4 := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p hp => by
      obtain ⟨hpr, hm, _⟩ := spec hp
      have := hpr.two_le
      omega)
    _ ≤ z := Nat.le_of_dvd (by dsimp [z]; positivity)
      ((Finset.prod_dvd_prod_of_subset S z.primeFactors id (fun p hp => (spec hp).2.2)).trans
        (Nat.prod_primeFactors_dvd z))
  have hbound : 2 * S.card ≤ a := by
    have hpos2 : 1 < 2 ^ a := Nat.one_lt_two_pow (by exact hpos.ne')
    have hpow : 2 ^ (2 * S.card) < 2 ^ (a + 1) := by
      rw [pow_mul, pow_succ]
      change 4 ^ S.card ≤ 2 ^ a + 1 at hsize
      norm_num
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hsource : ∑ p ∈ S, w p = S.card := calc
    ∑ p ∈ S, w p = ∑ _p ∈ S, 1 := Finset.sum_congr rfl (fun p hp => weight_one (spec hp).2.1)
    _ = S.card := by simp
  have hpart := Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ z) w
  have hledger : a + 1 = ∑ p ∈ P, w p := odd_ledger hn hpos
  change (∑ p ∈ S, w p) + _ = _ at hpart
  change a + 2 ≤ 2 * ∑ p ∈ P.filter (fun p => ¬ p ∣ z), w p
  omega

private theorem seed_not_seven {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : p % 8 ≠ 7 := by
  let : Fact p.Prime := ⟨hp⟩
  intro h7
  have hzero : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hzero
  have hs := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  exact ZMod.exists_sq_eq_neg_one_iff.mp (hneg ▸ hs.pow a) (by omega)

private theorem seed_weight_le_two {a e p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : (1 + p ^ e).factorization 2 ≤ 2 := by
  have h7 := seed_not_seven hp hp2 hd
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hrs : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
  have hrpow : ∀ i : ℕ, p ^ i % 8 = 1 ∨ p ^ i % 8 = p % 8 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with ih | ih <;> rw [ih] <;>
        rcases hrs with hr | hr | hr <;> rw [hr] <;> decide
  by_contra! h
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show 1 + p ^ e ≠ 0 by omega)).mpr (show 3 ≤ _ by omega)
  norm_num at d
  have hres := hrpow e
  omega

private theorem outside_exception_weight {a e p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (h3 : p ≠ 3) (h11 : p ≠ 11) :
    4 ^ (1 + p ^ e).factorization 2 ≤ p := by
  by_cases hl : 16 ≤ p
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 4) (seed_weight_le_two (e := e) hp hp2 hd)
    exact hb.trans hl
  have hone : p % 4 = 1 := by
    have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    have h7 := seed_not_seven hp hp2 hd
    have h15 : p ≠ 15 := by rintro rfl; norm_num at hp
    have h1 := hp.one_lt
    omega
  rw [weight_one hone, pow_one]
  have h1 := hp.one_lt
  omega

theorem exponent_outside_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < n.factorization 2) :
    let a := n.factorization 2
    a ≤ 2 * ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ a + 1),
      (1 + p ^ n.factorization p).factorization 2 + 1 := by
  intro a
  let P := n.primeFactors.erase 2
  let z := 2 ^ a + 1
  let S := P.filter (fun p => p ∣ z)
  let E := S.filter (fun p => p = 3 ∨ p = 11)
  let D := S.filter (fun p => ¬ (p = 3 ∨ p = 11))
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have spec {p} (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a + 1 := by
    obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpP
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2, hd⟩
  have hE : ∏ p ∈ E, 4 ^ w p ≤ 8 * ∏ p ∈ E, p := calc
    _ ≤ ∏ _p ∈ E, 16 := Finset.prod_le_prod' fun p hp => by
      have h := spec (Finset.mem_filter.mp hp).1
      exact Nat.pow_le_pow_right (by decide : 0 < 4) (seed_weight_le_two h.1 h.2.1 h.2.2)
    _ = 16 ^ E.card := by simp
    _ ≤ _ := by
      have hall : ∀ F ∈ ({3, 11} : Finset ℕ).powerset,
          16 ^ F.card ≤ 8 * ∏ p ∈ F, p := by decide
      apply hall E (Finset.mem_powerset.mpr ?_)
      intro p hp
      simpa using (Finset.mem_filter.mp hp).2
  have hD : ∏ p ∈ D, 4 ^ w p ≤ ∏ p ∈ D, p := Finset.prod_le_prod' fun p hp => by
    obtain ⟨hS, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hp2, hd⟩ := spec hS
    exact outside_exception_weight hp hp2 hd (fun h => he (Or.inl h)) (fun h => he (Or.inr h))
  have hproducts (f : ℕ → ℕ) : (∏ p ∈ E, f p) * (∏ p ∈ D, f p) = ∏ p ∈ S, f p :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => p = 3 ∨ p = 11) f
  have hr : ∏ p ∈ S, p ≤ z := by
    apply Nat.le_of_dvd (by dsimp [z]; positivity)
    apply (Finset.prod_dvd_prod_of_subset S z.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd z)
    intro p hp
    obtain ⟨hpp, _, hd⟩ := spec hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hd, by dsimp [z]; positivity⟩
  have hsize : 4 ^ (∑ p ∈ S, w p) ≤ 8 * z := calc
    _ = ∏ p ∈ S, 4 ^ w p := Finset.prod_pow_eq_pow_sum .. |>.symm
    _ = _ := (hproducts _).symm
    _ ≤ _ := Nat.mul_le_mul hE hD
    _ = 8 * ∏ p ∈ S, p := by rw [mul_assoc, hproducts (fun p => p)]
    _ ≤ 8 * z := by omega
  have hbound : 2 * (∑ p ∈ S, w p) ≤ a + 3 := by
    have hpow : 2 ^ (2 * ∑ p ∈ S, w p) < 2 ^ (a + 4) := by
      rw [pow_mul, pow_add]
      change 4 ^ (∑ p ∈ S, w p) ≤ 8 * (2 ^ a + 1) at hsize
      have hpos2 : 1 < 2 ^ a := Nat.one_lt_two_pow (by exact hpos.ne')
      norm_num
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hpart := Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ z) w
  have hledger : a + 1 = ∑ p ∈ P, w p := odd_ledger hn hpos
  change (∑ p ∈ S, w p) + _ = _ at hpart
  change a ≤ 2 * (∑ p ∈ P.filter (fun p => ¬ p ∣ z), w p) + 1
  omega

theorem scaled_exponent_outside_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < n.factorization 2) (k : ℕ) :
    let a := n.factorization 2
    let W := ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ a + 1),
      (1 + p ^ n.factorization p).factorization 2
    k * (a + 1) ≤ k * W + 2 * a + 2 * k * 2 ^ k := by
  intro a W
  let P := n.primeFactors.erase 2
  let z := 2 ^ a + 1
  let S := P.filter (fun p => p ∣ z)
  let E := S.filter (fun p => p < 2 ^ k)
  let D := S.filter (fun p => ¬ p < 2 ^ k)
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have spec {p} (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a + 1 := by
    obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpP
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2, hd⟩
  have hsmall : E.card ≤ 2 ^ k := by
    have hsub : E ⊆ Finset.range (2 ^ k) := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hlarge : k * D.card ≤ a := by
    have hsize : 2 ^ (k * D.card) ≤ z := calc
      _ = ∏ _p ∈ D, 2 ^ k := by simp [pow_mul]
      _ ≤ ∏ p ∈ D, p := Finset.prod_le_prod' fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
      _ ≤ z := by
        apply Nat.le_of_dvd (by dsimp [z]; positivity)
        apply (Finset.prod_dvd_prod_of_subset D z.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd z)
        intro p hp
        obtain ⟨hpp, _, hd⟩ := spec (Finset.mem_filter.mp hp).1
        exact Nat.mem_primeFactors.mpr ⟨hpp, hd, by dsimp [z]; positivity⟩
    have hpow : 2 ^ (k * D.card) < 2 ^ (a + 1) := by
      rw [pow_succ]
      change _ ≤ 2 ^ a + 1 at hsize
      have := Nat.one_lt_two_pow (show a ≠ 0 from hpos.ne')
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hweight : (∑ p ∈ S, w p) ≤ 2 * S.card := calc
    _ ≤ ∑ _p ∈ S, 2 := Finset.sum_le_sum fun p hp => by
      obtain ⟨hpp, hp2, hd⟩ := spec hp
      exact seed_weight_le_two hpp hp2 hd
    _ = _ := by simp [Nat.mul_comm]
  have hcard : E.card + D.card = S.card := by
    simpa [E, D] using Finset.sum_filter_add_sum_filter_not S (fun p => p < 2 ^ k) (fun _ => (1 : ℕ))
  have hpart : (∑ p ∈ S, w p) + W = a + 1 := by
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ z) w).trans (odd_ledger hn hpos).symm
  have h := Nat.mul_le_mul_left k hweight
  have hsmall' := Nat.mul_le_mul_left k hsmall
  rw [← hpart, Nat.mul_add]
  rw [← hcard] at h
  nlinarith

theorem only_seed_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hall : ∀ p ∈ n.primeFactors.erase 2, p ∣ 2 ^ n.factorization 2 + 1) :
    n = 6 := by
  have hz : (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
    exact hd (hall p hm)
  have h1 : n.factorization 2 ≤ 1 := by
    by_cases hpos : 0 < n.factorization 2
    · simpa [hz] using exponent_outside_seed hn hpos
    · omega
  obtain h | h | h := small_two_exponent hn (by omega)
  · exact h
  · subst n
    have : 2 ≤ (60 : ℕ).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    omega
  · subst n
    have hlo : 1 ≤ (90 : ℕ).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    have hv : (90 : ℕ).factorization 2 = 1 := by omega
    have hd := hall 5 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])
    rw [hv] at hd
    norm_num at hd

private theorem weight_le_base_weight {p e : ℕ} (hp : Odd p) :
    (1 + p ^ e).factorization 2 ≤ (1 + p).factorization 2 := by
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨t, rfl⟩ := he
    have ht : (p ^ t) % 2 = 1 := Nat.odd_iff.mp hp.pow
    have hres : p ^ t % 4 = 1 ∨ p ^ t % 4 = 3 := by omega
    have hs : (p ^ (t + t)) % 4 = 1 := by
      rw [pow_add, Nat.mul_mod]
      rcases hres with h | h <;> rw [h]
    have hweight := weight_one (e := 1) hs
    rw [pow_one] at hweight
    rw [hweight]
    have := Nat.odd_iff.mp hp
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  · have hpo := Nat.odd_iff.mp hp
    have heo := Nat.odd_iff.mp he
    have hm := emultiplicity_pow_sub_pow_of_prime (R := ℤ)
      (x := (p : ℤ)) (y := -1) (n := e) Int.prime_two
      (by omega) (by omega) (by omega)
    rw [he.neg_one_pow] at hm
    simp only [sub_neg_eq_add] at hm
    have hmul : emultiplicity 2 (1 + p ^ e) = emultiplicity 2 (1 + p) := by
      rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
      push_cast
      simpa only [add_comm] using hm
    apply le_of_eq
    rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
      ← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (by positivity),
      padicValNat_eq_emultiplicity (by positivity), hmul]

theorem exponent_bounded_by_nonseed_bases {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hB : ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ n.factorization 2 + 1 → p ≤ B) :
    n.factorization 2 ≤ 2 * (∑ p ∈ B.primesLE, (1 + p).factorization 2) + 1 := by
  by_cases hpos : 0 < n.factorization 2
  · let T := (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1)
    have hsub : T ⊆ B.primesLE := by
      intro p hp
      obtain ⟨hP, hd⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hP).2
      exact Nat.mem_primesLE.mpr ⟨hB p hP hd, hpr⟩
    have hW : (∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2) ≤
        ∑ p ∈ B.primesLE, (1 + p).factorization 2 := calc
      _ ≤ ∑ p ∈ T, (1 + p).factorization 2 := Finset.sum_le_sum fun p hp => by
        obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
        exact weight_le_base_weight ((Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    exact (exponent_outside_seed hn hpos).trans (by change 2 * (∑ p ∈ T, _) + 1 ≤ _; omega)
  · omega

theorem exponent_le_twice_nonseed_bound {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hB : ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ n.factorization 2 + 1 → p ≤ B) :
    n.factorization 2 ≤ 2 * B + 1 := by
  have hsub : B.primesLE ⊆ Finset.range (B + 1) :=
    fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  have hsum : (∑ p ∈ B.primesLE, (1 + p).factorization 2) ≤
      ((B + 1).factorial).factorization 2 := calc
    _ ≤ ∑ p ∈ Finset.range (B + 1), (1 + p).factorization 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (fun _ _ => by positivity)]
      simp only [add_comm]
  rw [Nat.factorization_def _ Nat.prime_two] at hsum
  have hfac := padicValNat_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero B)
  change padicValNat 2 (B + 1).factorial < B + 1 at hfac
  have := exponent_bounded_by_nonseed_bases hn hB
  omega

theorem large_nonseed_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h6 : n ≠ 6) :
    ∃ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧
      n.factorization 2 ≤ 2 * p + 1 := by
  let T := (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1)
  have hT : T.Nonempty := by
    by_contra hempty
    apply h6 (only_seed_primes hn ?_)
    intro p hp
    by_contra hd
    exact hempty ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  have hm := Finset.mem_filter.mp (T.max'_mem hT)
  refine ⟨_, hm.1, hm.2, exponent_le_twice_nonseed_bound hn ?_⟩
  exact fun p hp hd => T.le_max' p (Finset.mem_filter.mpr ⟨hp, hd⟩)

end LeftToSolve.Erdos1052
