import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! A factor of 1093 in the dyadic unitary-divisor sum forces five distinct
odd prime squares in a unitary perfect number. The explicit witnesses allow
the conclusion to be used without factoring the number itself. -/

namespace SeedCertificates

/-- A complete prime factorization of the group-order candidate and a Lucas witness. -/
private theorem lucasCert (n g : ℕ) (f : List ℕ) (hf : f.prod = n)
    (hp : ∀ q ∈ f, q.Prime)
    (hpow : npowBinRecAuto n (g : ZMod (n + 1)) = 1)
    (hchecks : f.all (fun q => decide (npowBinRecAuto (n / q) (g : ZMod (n + 1)) ≠ 1)) = true) :
    (n + 1).Prime := by
  apply lucas_primality (n + 1) (g : ZMod (n + 1))
  · rw [Nat.add_sub_cancel]
    change npowRecAuto n (g : ZMod (n + 1)) = 1
    rwa [npowRec_eq_npowBinRec]
  · intro q hq hd
    rw [Nat.add_sub_cancel] at hd ⊢
    rw [← hf] at hd
    have hm : q ∈ f := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun x hx => Nat.prime_iff.mp (hp x hx)) hd
    have hv := List.all_eq_true.mp hchecks q hm
    change npowRecAuto (n / q) (g : ZMod (n + 1)) ≠ 1
    rw [npowRec_eq_npowBinRec]
    exact of_decide_eq_true hv

theorem prime8861085190774909 : Nat.Prime 8861085190774909 := by
  apply lucasCert 8861085190774908 6 [2, 2, 3, 3, 7, 13, 1543, 2953, 593627]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · decide
  · decide

theorem prime556338525912325157 : Nat.Prime 556338525912325157 := by
  apply lucasCert 556338525912325156 3 [2, 2, 7, 11, 13, 37, 658303, 5704499]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · decide
  · decide

theorem first_seed_dvd : 8861085190774909 ∣ (2 : ℕ) ^ 182 + 1 := by decide
theorem second_seed_dvd : 556338525912325157 ∣ (2 : ℕ) ^ 182 + 1 := by decide

end SeedCertificates

namespace UnitaryPerfect1093

open OMA.R_Erdos1052_erdos_1052_R2

set_option maxRecDepth 4096 in
theorem seed_multiple {a : ℕ} (h : 1093 ∣ 2 ^ a + 1) :
    2 ^ 182 + 1 ∣ 2 ^ a + 1 := by
  have order : orderOf (2 : ZMod 1093) = 364 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
    intro p hp hd
    rw [show 364 = 2 * (2 * (7 * 13)) by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h]; decide
  have cast := (ZMod.natCast_eq_zero_iff ..).mpr h
  have hpow : (2 : ZMod 1093)^a = -1 := by push_cast at cast; linear_combination cast
  have hfin : IsOfFinOrder (2 : ZMod 1093) := orderOf_ne_zero_iff.mp (by rw [order]; decide)
  have half : (2 : ZMod 1093)^182 = -1 := by decide
  have hr := hfin.pow_eq_pow_iff_modEq.mp (hpow.trans half.symm)
  rw [order] at hr
  change a % 364 = 182 at hr
  have ha : a = 182 * (2 * (a / 364) + 1) := by omega
  rw [ha, pow_mul]
  simpa only [one_pow] using (show Odd (2 * (a / 364) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ 182) 1

private theorem component_mem {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩

private theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  have hsum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  rw [← hsum]
  exact Finset.dvd_prod_of_mem _ hm

private theorem single_of_not_square {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hns : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have h₁ := (hp.dvd_iff_one_le_factorization hn.2.ne').mp hd
  rw [hp.pow_dvd_iff_le_factorization hn.2.ne'] at hns
  omega

private theorem two_components_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  have hsum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  rw [← hsum, ← Finset.mul_prod_erase _ _ hp]
  exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨hne.symm,hq⟩))

private theorem simple_forces {n q m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hd : q ∣ n) (hm : m.Coprime 2) (hshift : m ∣ 1 + q) :
    q ^ 2 ∣ n ∨ m ∣ n := by
  by_cases hs : q ^ 2 ∣ n
  · exact Or.inl hs
  · have val := single_of_not_square hn hq hd hs
    have h := component_dvd hn (component_mem hn hq hd)
    rw [val, pow_one] at h
    exact Or.inr (hm.dvd_of_dvd_mul_left (hshift.trans h))

private theorem shared_divisor {n p q m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (hm : m.Coprime 2) (h₁ : m ∣ 1 + p ^ n.factorization p)
    (h₂ : m ∣ 1 + q ^ n.factorization q) : m ^ 2 ∣ n := by
  apply (hm.pow_left 2).dvd_of_dvd_mul_left
  rw [pow_two]
  exact (Nat.mul_dvd_mul h₁ h₂).trans (two_components_dvd hn hp hq hne)

theorem five_square_witnesses {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : 1093 ∣ 2 ^ n.factorization 2 + 1) :
    1093 ^ 2 ∣ n ∧
    (5 ^ 2 ∣ n ∨ 29 ^ 2 ∣ n) ∧
    (3 ^ 2 ∣ n ∨ 53 ^ 2 ∣ n) ∧
    (79 ^ 2 ∣ n ∨ 157 ^ 2 ∣ n ∨ 556338525912325157 ^ 2 ∣ n) ∧
    (7 ^ 2 ∣ n ∨ 31751 ^ 2 ∣ n ∨ 8861085190774909 ^ 2 ∣ n) := by
  have ha : 0 < n.factorization 2 := by
    by_contra! he
    have he' : n.factorization 2 = 0 := by omega
    rw [he'] at h
    exact (by decide : ¬1093 ∣ (2 : ℕ)^0 + 1) h
  have hm := component_mem hn Nat.prime_two (Nat.dvd_of_factorization_pos ha.ne')
  have hd := component_dvd hn hm
  rw [add_comm] at hd
  have hseed := seed_multiple h
  have hbase : 2 ^ 182 + 1 ∣ n :=
    (by decide : Nat.Coprime (2 ^ 182 + 1) 2).dvd_of_dvd_mul_left (hseed.trans hd)
  have h29 := (by decide : 29 ∣ 2 ^ 182 + 1).trans hbase
  have h53 := (by decide : 53 ∣ 2 ^ 182 + 1).trans hbase
  have h157 := (by decide : 157 ∣ 2 ^ 182 + 1).trans hbase
  have hP := SeedCertificates.second_seed_dvd.trans hbase
  have hQ := SeedCertificates.first_seed_dvd.trans hbase
  refine ⟨(by decide : 1093 ^ 2 ∣ 2 ^ 182 + 1).trans hbase, ?_, ?_, ?_, ?_⟩
  · by_cases hsq : 29 ^ 2 ∣ n
    · exact Or.inr hsq
    · left
      have hp : Nat.Prime 29 := by decide
      apply shared_divisor hn hm (component_mem hn hp h29) (by decide) (by decide)
      · rw [add_comm]
        exact (by decide : 5 ∣ 2 ^ 182 + 1).trans hseed
      · rw [single_of_not_square hn hp h29 hsq, pow_one]
        decide
  · exact (simple_forces hn (by decide : Nat.Prime 53) h53 (by decide : Nat.Coprime (3^2) 2)
      (by decide)).symm
  · by_cases hs : 157 ^ 2 ∣ n
    · exact Or.inr (Or.inl hs)
    by_cases ht : 556338525912325157 ^ 2 ∣ n
    · exact Or.inr (Or.inr ht)
    left
    have hp : Nat.Prime 157 := by norm_num
    have hq := SeedCertificates.prime556338525912325157
    apply shared_divisor hn (component_mem hn hp h157) (component_mem hn hq hP)
      (by decide) (by decide)
    · rw [single_of_not_square hn hp h157 hs, pow_one]
      decide
    · rw [single_of_not_square hn hq hP ht, pow_one]
      decide
  · rcases simple_forces hn SeedCertificates.prime8861085190774909 hQ
        (by decide : Nat.Coprime 31751 2) (by decide) with hs | h31751
    · exact Or.inr (Or.inr hs)
    · rcases simple_forces hn (by norm_num : Nat.Prime 31751) h31751
          (by decide : Nat.Coprime (7^2) 2) (by decide) with hs | hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inl hs


theorem five_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : 1093 ∣ 2 ^ n.factorization 2 + 1) :
    5 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card := by
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
  have mem {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : p ^ 2 ∣ n) : p ∈ R := by
    have he := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hs
    exact Finset.mem_filter.mpr ⟨component_mem hn hp (Nat.dvd_of_factorization_pos (by omega)), hodd, he⟩
  let group := fun p : ℕ =>
    if p = 1093 then 0 else if p = 5 ∨ p = 29 then 1 else
    if p = 3 ∨ p = 53 then 2 else if p = 79 ∨ p = 157 ∨ p = 556338525912325157 then 3 else 4
  have img {p i : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
      (val : group p = i) (hs : p ^ 2 ∣ n) : i ∈ R.image group :=
    Finset.mem_image.mpr ⟨p, mem hp hodd hs, val⟩
  obtain ⟨h0,h1,h2,h3,h4⟩ := five_square_witnesses hn h
  have sub : ({0, 1, 2, 3, 4} : Finset ℕ) ⊆ R.image group := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    refine ⟨img (by norm_num : Nat.Prime 1093) (by decide) (by decide) h0, ?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h <;> exact img (by norm_num) (by decide) (by decide) h
    · rcases h2 with h | h <;> exact img (by norm_num) (by decide) (by decide) h
    · rcases h3 with h | h | h
      · exact img (by norm_num) (by decide) (by decide) h
      · exact img (by norm_num) (by decide) (by decide) h
      · exact img SeedCertificates.prime556338525912325157 (by decide) (by decide) h
    · rcases h4 with h | h | h
      · exact img (by norm_num) (by decide) (by decide) h
      · exact img (by norm_num) (by decide) (by decide) h
      · exact img SeedCertificates.prime8861085190774909 (by decide) (by decide) h
  exact (show ({0,1,2,3,4} : Finset ℕ).card = 5 by decide) ▸
    (Finset.card_le_card sub).trans Finset.card_image_le

end UnitaryPerfect1093
