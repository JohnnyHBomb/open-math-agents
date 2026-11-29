import Mathlib

/-!
For a prime row q write q + 1 = 2^k f(q). This extends the bounded-chain
argument for Erdős 1052 from k ≤ 4 to k ≤ 6, and controls certain rows
of unbounded valuation through their residues modulo 5. The finite matching
count uses the rank-layer argument of Pixelstorm44, team note 343853.
-/

namespace Erdos1052.DyadicChains

private def rank (x : ℕ) : ℕ :=
  if x % 5 = 1 then 31 - x % 31
  else if x % 5 = 2 then 31
  else if x % 5 = 3 then 38 - x % 7
  else 0

private theorem nonzero_residue {x p : ℕ} (hx : x.Prime) (hp : p.Prime)
    (hpx : p < x) : x % p ≠ 0 := by
  intro h
  have hpx' := (Nat.prime_dvd_prime_iff_eq hp hx).mp (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem residues_eight {a b : ℕ} (ha : 0 < a) (ha' : a < 5)
    (hb : 0 < b) (hb' : b < 5) (h : (b + 1) % 5 = (3 * a) % 5) :
    (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 1) := by
  interval_cases a <;> interval_cases b <;> norm_num at *

private theorem residues_thirtytwo {a b : ℕ} (ha : 0 < a) (ha' : a < 5)
    (hb : 0 < b) (hb' : b < 5) (h : (b + 1) % 5 = (2 * a) % 5) :
    (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 2) := by
  interval_cases a <;> interval_cases b <;> norm_num at *

private theorem rank_step {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxl : 31 < x) (hyl : 31 < y) (h : y + 1 = 8 * x ∨ y + 1 = 32 * x) :
    rank x < rank y := by
  have x5 := nonzero_residue hx (by decide : Nat.Prime 5) (by omega)
  have y5 := nonzero_residue hy (by decide : Nat.Prime 5) (by omega)
  have x7 := nonzero_residue hx (by decide : Nat.Prime 7) (by omega)
  have y7 := nonzero_residue hy (by decide : Nat.Prime 7) (by omega)
  have x31 := nonzero_residue hx (by decide : Nat.Prime 31) hxl
  have y31 := nonzero_residue hy (by decide : Nat.Prime 31) hyl
  rcases h with h | h
  · have h5 := congrArg (fun z : ℕ => z % 5) h
    have h7 := congrArg (fun z : ℕ => z % 7) h
    change (y + 1) % 5 = (8 * x) % 5 at h5
    change (y + 1) % 7 = (8 * x) % 7 at h7
    rw [Nat.add_mod, Nat.mul_mod] at h5 h7
    norm_num only [Nat.reduceMod, one_mul, Nat.mod_mod] at h5 h7
    have hh := residues_eight (Nat.pos_of_ne_zero x5) (Nat.mod_lt x (by decide))
        (Nat.pos_of_ne_zero y5) (Nat.mod_lt y (by decide)) h5
    clear h h5
    rcases hh with h | h | h <;> simp [rank, h.1, h.2] <;> omega
  · have h5 := congrArg (fun z : ℕ => z % 5) h
    have h31 := congrArg (fun z : ℕ => z % 31) h
    change (y + 1) % 5 = (32 * x) % 5 at h5
    change (y + 1) % 31 = (32 * x) % 31 at h31
    rw [Nat.add_mod, Nat.mul_mod] at h5 h31
    norm_num only [Nat.reduceMod, one_mul, Nat.mod_mod] at h5 h31
    have hh := residues_thirtytwo (Nat.pos_of_ne_zero x5) (Nat.mod_lt x (by decide))
        (Nat.pos_of_ne_zero y5) (Nat.mod_lt y (by decide)) h5
    clear h h5
    rcases hh with h | h | h <;> simp [rank, h.1, h.2] <;> omega

private theorem target_residue {x y k : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxl : 3 < x) (hyl : 3 < y) (edge : y + 1 = 2 ^ k * x) : y % 3 = 1 := by
  have hx3 := nonzero_residue hx (by decide : Nat.Prime 3) hxl
  have hy3 := nonzero_residue hy (by decide : Nat.Prime 3) hyl
  by_contra h
  have hd : 3 ∣ y + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [edge] at hd
  obtain hd | hd := (by decide : Nat.Prime 3).dvd_mul.mp hd
  · exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  · exact hx3 (Nat.mod_eq_zero_of_dvd hd)

private theorem internal_multiplier {x y k : ℕ} (hx : x % 3 = 1) (hy : y % 3 = 1)
    (kl : 2 ≤ k) (ku : k ≤ 6) (edge : y + 1 = 2 ^ k * x) :
    y + 1 = 8 * x ∨ y + 1 = 32 * x := by
  have h := congrArg (fun t : ℕ => t % 3) edge
  change (y + 1) % 3 = (2 ^ k * x) % 3 at h
  rw [Nat.add_mod, Nat.mul_mod, hx, hy] at h
  interval_cases k
  · norm_num at h
  · exact Or.inl edge
  · norm_num at h
  · exact Or.inr edge
  · norm_num at h

theorem dyadic_prime_chain_bound {length : ℕ} (p k : ℕ → ℕ)
    (prime : ∀ i ≤ length, (p i).Prime)
    (large : ∀ i ≤ length, 31 < p i)
    (exponents : ∀ i < length, 2 ≤ k i ∧ k i ≤ 6)
    (edges : ∀ i < length, p (i + 1) + 1 = 2 ^ (k i) * p i) :
    length ≤ 38 := by
  have ternary (i : ℕ) (hi : i < length) : p (i + 1) % 3 = 1 :=
    target_residue (prime i (by omega)) (prime (i+1) (by omega))
      (by have := large i (by omega); omega)
      (by have := large (i+1) (by omega); omega) (edges i hi)
  have step (i : ℕ) (hi : i + 1 < length) : rank (p (i+1)) < rank (p (i+2)) := by
    apply rank_step (prime _ (by omega)) (prime _ (by omega))
      (large _ (by omega)) (large _ (by omega))
    exact internal_multiplier (ternary i (by omega)) (ternary (i+1) hi)
      (exponents (i+1) hi).1 (exponents (i+1) hi).2 (edges (i+1) hi)
  have lower (i : ℕ) (hi : i + 1 ≤ length) : i ≤ rank (p (i+1)) := by
    induction i with
    | zero => omega
    | succ i ih =>
        have h₁ := ih (by omega)
        have h₂ := step i (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h₁ h₂)
  cases length with
  | zero => omega
  | succ i =>
      have hl := lower i (by omega)
      have h7 := nonzero_residue (prime (i+1) (by omega)) (by decide : Nat.Prime 7)
        (by have := large (i+1) (by omega); omega)
      unfold rank at hl
      split_ifs at hl <;> omega

private theorem count_ranked_matching (rows : Finset ℕ) (f : ℕ → ℕ)
    (inj : (rows : Set ℕ).InjOn f)
    (down : ∀ q ∈ rows, f q ∈ rows → rank (f q) < rank q)
    (upper : ∀ q ∈ rows, rank q < 38) :
    rows.card ≤ 38 * (rows.filter (fun q => f q ∉ rows)).card := by
  classical
  let exits := rows.filter (fun q => f q ∉ rows)
  let layer (i : ℕ) := rows.filter (fun q => rank q < i)
  have count (i : ℕ) : (layer i).card ≤ i * exits.card := by
    induction i with
    | zero => simp [layer]
    | succ i ih =>
        let s := layer (i + 1)
        have hin : (s.filter (fun q => f q ∈ rows)).card ≤ (layer i).card := by
          apply Finset.card_le_card_of_injOn f
          · intro q hq
            obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hq
            obtain ⟨hr, hi⟩ := Finset.mem_filter.mp hs
            exact Finset.mem_filter.mpr ⟨hf, by have := down q hr hf; omega⟩
          · apply inj.mono
            intro q hq
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hout : (s.filter (fun q => f q ∉ rows)).card ≤ exits.card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hf⟩
        have eq := Finset.card_filter_add_card_filter_not (s := s) (fun q => f q ∈ rows)
        change s.card ≤ (i + 1) * exits.card
        rw [Nat.add_mul, one_mul]
        omega
  have allrows : layer 38 = rows := Finset.filter_true_of_mem upper
  simpa only [allrows] using count 38

private theorem upper_rank {q : ℕ} (hq : q.Prime) (hl : 31 < q) : rank q < 38 := by
  have h7 := nonzero_residue hq (by decide : Nat.Prime 7) (by omega)
  unfold rank
  split_ifs <;> omega

theorem dyadic_matching_bound (rows : Finset ℕ) (f k : ℕ → ℕ)
    (prime : ∀ q ∈ rows, q.Prime ∧ (f q).Prime)
    (large : ∀ q ∈ rows, 31 < q ∧ 31 < f q)
    (exponents : ∀ q ∈ rows, 2 ≤ k q ∧ k q ≤ 6)
    (edges : ∀ q ∈ rows, q + 1 = 2 ^ (k q) * f q)
    (inj : (rows : Set ℕ).InjOn f) :
    rows.card ≤ 38 * (rows.filter (fun q => f q ∉ rows)).card := by
  classical
  have ternary (q : ℕ) (hq : q ∈ rows) : q % 3 = 1 :=
    target_residue (prime q hq).2 (prime q hq).1
      (by have := (large q hq).2; omega) (by have := (large q hq).1; omega) (edges q hq)
  have down (q : ℕ) (hq : q ∈ rows) (hf : f q ∈ rows) : rank (f q) < rank q :=
    rank_step (prime q hq).2 (prime q hq).1 (large q hq).2 (large q hq).1
      (internal_multiplier (ternary _ hf) (ternary _ hq)
        (exponents q hq).1 (exponents q hq).2 (edges q hq))
  exact count_ranked_matching rows f inj down (fun q hq => upper_rank (prime q hq).1 (large q hq).1)

def phase (q : ℕ) : ℕ :=
  if q % 5 = 1 then 1 else if q % 5 = 2 then 2 else if q % 5 = 3 then 3 else 0

private theorem pow_mod_four {m : ℕ} (hm : 2 ^ 4 ≡ 1 [MOD m]) (k : ℕ) :
    2 ^ k ≡ 2 ^ (k % 4) [MOD m] := by
  calc
    2 ^ k = 2 ^ (k % 4) * (2 ^ 4) ^ (k / 4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (k % 4) * 1 ^ (k / 4) [MOD m] :=
      (Nat.ModEq.refl _).mul (hm.pow _)
    _ = _ := by simp

theorem dyadic_phase_step {x y k : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxl : 5 < x) (hyl : 5 < y) (hx3 : x % 3 = 1) (hy3 : y % 3 = 1)
    (edge : y + 1 = 2 ^ k * x) :
    phase x < phase y ∨
      (x % 5 = 1 ∧ y % 5 = 1 ∧ k % 4 = 1) ∨
      (x % 5 = 3 ∧ y % 5 = 3 ∧ k % 4 = 3) := by
  have x5 := nonzero_residue hx (by decide : Nat.Prime 5) hxl
  have y5 := nonzero_residue hy (by decide : Nat.Prime 5) hyl
  have h3 := congrArg (fun z : ℕ => z % 3) edge
  have h5 := congrArg (fun z : ℕ => z % 5) edge
  change (y + 1) % 3 = (2 ^ k * x) % 3 at h3
  change (y + 1) % 5 = (2 ^ k * x) % 5 at h5
  rw [Nat.add_mod, Nat.mul_mod, hx3, hy3, (pow_mod_four (m:=3) (by decide) k : _ = _)] at h3
  rw [Nat.add_mod, Nat.mul_mod, (pow_mod_four (m:=5) (by decide) k : _ = _)] at h5
  have lim := Nat.mod_lt k (by decide : 0 < 4)
  obtain h | h | h | h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  · norm_num [h] at h3
  · rw [h] at h5
    norm_num only [Nat.reducePow, Nat.reduceMod] at h5
    have hh := residues_thirtytwo (Nat.pos_of_ne_zero x5) (Nat.mod_lt x (by decide))
        (Nat.pos_of_ne_zero y5) (Nat.mod_lt y (by decide)) h5
    rcases hh with hh | hh | hh <;> simp [phase, hh.1, hh.2, h]
  · norm_num [h] at h3
  · rw [h] at h5
    norm_num only [Nat.reducePow, Nat.reduceMod] at h5
    have hh := residues_eight (Nat.pos_of_ne_zero x5) (Nat.mod_lt x (by decide))
        (Nat.pos_of_ne_zero y5) (Nat.mod_lt y (by decide)) h5
    rcases hh with hh | hh | hh <;> simp [phase, hh.1, hh.2, h]

private theorem advance_rank {x y : ℕ} (hx31 : x % 31 ≠ 0)
    (h : phase x < phase y) : rank x < rank y := by
  unfold phase at h
  unfold rank
  split_ifs at h ⊢ <;> omega

private theorem pow_one_of_dvd {m d k : ℕ} (h : 2 ^ d ≡ 1 [MOD m]) (hk : d ∣ k) :
    2 ^ k ≡ 1 [MOD m] := by
  obtain ⟨a, rfl⟩ := hk
  simpa [pow_mul] using h.pow a

private theorem unbounded_rank_step {x y k : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxl : 31 < x) (hyl : 31 < y) (hx3 : x % 3 = 1) (hy3 : y % 3 = 1)
    (edge : y + 1 = 2 ^ k * x)
    (loop_one : x % 5 = 1 → y % 5 = 1 → 5 ∣ k)
    (loop_three : x % 5 = 3 → y % 5 = 3 → 3 ∣ k) : rank x < rank y := by
  have x31 := nonzero_residue hx (by decide : Nat.Prime 31) hxl
  rcases dyadic_phase_step hx hy (by omega) (by omega) hx3 hy3 edge with adv | h | h
  · exact advance_rank x31 adv
  · obtain ⟨x1, y1, _⟩ := h
    have hp : 2 ^ k % 31 = 1 := pow_one_of_dvd (m:=31) (by decide) (loop_one x1 y1)
    have hm := congrArg (fun z : ℕ => z % 31) edge
    change (y + 1) % 31 = (2 ^ k * x) % 31 at hm
    rw [Nat.add_mod, Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hm
    simp [rank, x1, y1]
    omega
  · obtain ⟨x3', y3', _⟩ := h
    have x7 := nonzero_residue hx (by decide : Nat.Prime 7) (by omega)
    have hp : 2 ^ k % 7 = 1 := pow_one_of_dvd (m:=7) (by decide) (loop_three x3' y3')
    have hm := congrArg (fun z : ℕ => z % 7) edge
    change (y + 1) % 7 = (2 ^ k * x) % 7 at hm
    rw [Nat.add_mod, Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hm
    simp [rank, x3', y3']
    omega

theorem unbounded_dyadic_matching_bound (rows : Finset ℕ) (f k : ℕ → ℕ)
    (prime : ∀ q ∈ rows, q.Prime ∧ (f q).Prime)
    (large : ∀ q ∈ rows, 31 < q ∧ 31 < f q)
    (edges : ∀ q ∈ rows, q + 1 = 2 ^ (k q) * f q)
    (loop_one : ∀ q ∈ rows, f q ∈ rows → f q % 5 = 1 → q % 5 = 1 → 5 ∣ k q)
    (loop_three : ∀ q ∈ rows, f q ∈ rows → f q % 5 = 3 → q % 5 = 3 → 3 ∣ k q)
    (inj : (rows : Set ℕ).InjOn f) :
    rows.card ≤ 38 * (rows.filter (fun q => f q ∉ rows)).card := by
  have ternary (q : ℕ) (hq : q ∈ rows) : q % 3 = 1 :=
    target_residue (prime q hq).2 (prime q hq).1
      (by have := (large q hq).2; omega) (by have := (large q hq).1; omega) (edges q hq)
  apply count_ranked_matching rows f inj _ (fun q hq => upper_rank (prime q hq).1 (large q hq).1)
  intro q hq hf
  exact unbounded_rank_step (prime q hq).2 (prime q hq).1 (large q hq).2 (large q hq).1
    (ternary _ hf) (ternary _ hq) (edges q hq) (loop_one q hq hf) (loop_three q hq hf)

theorem full_dyadic_matching_bound (rows : Finset ℕ) (f k : ℕ → ℕ)
    (prime : ∀ q ∈ rows, q.Prime)
    (targets : ∀ q ∈ rows, f q = 1 ∨ ((f q).Prime ∧ 2 < f q))
    (exponents : ∀ q ∈ rows, 2 ≤ k q)
    (edges : ∀ q ∈ rows, q + 1 = 2 ^ (k q) * f q)
    (inj : ∀ q ∈ rows, ∀ s ∈ rows, f q ≠ 1 → f q = f s → q = s) :
    let high := rows.filter (fun q => 7 ≤ k q)
    let terminal := rows.filter (fun q => k q ≤ 6 ∧ f q ≠ 1 ∧ f q ∉ rows)
    rows.card ≤ 39 * (high.card + 13) + 38 * terminal.card := by
  classical
  intro high terminal
  let low := rows.filter (fun q => k q ≤ 6 ∧ 31 < f q)
  let small := rows.filter (fun q => f q ≠ 1 ∧ f q ≤ 31)
  let mersennes : Finset ℕ := {3, 7, 31}
  let oddPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
  have smallCount : small.card ≤ 10 := by
    have embed : small.card ≤ oddPrimes.card := by
      apply Finset.card_le_card_of_injOn f
      · intro q hq
        obtain ⟨hr, h1, h31⟩ := Finset.mem_filter.mp hq
        obtain he | ⟨hp, hgt⟩ := targets q hr
        · contradiction
        · have test : ∀ r ≤ 31, 2 < r → r.Prime → r ∈ oddPrimes := by decide
          exact test (f q) h31 hgt hp
      · intro q hq s hs he
        exact inj q (Finset.mem_filter.mp hq).1 s (Finset.mem_filter.mp hs).1
          (Finset.mem_filter.mp hq).2.1 he
    exact embed.trans (by decide)
  have discardSubset : rows \ low ⊆ high ∪ small ∪ mersennes := by
    intro q hq
    obtain ⟨hr, hl⟩ := Finset.mem_sdiff.mp hq
    by_cases hk : 7 ≤ k q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hk⟩))
    have ku : k q ≤ 6 := by omega
    have hs : f q ≤ 31 := by
      by_contra! h
      exact hl (Finset.mem_filter.mpr ⟨hr, ku, h⟩)
    by_cases h1 : f q = 1
    · apply Finset.mem_union_right
      have he := edges q hr
      rw [h1, mul_one] at he
      have kl := exponents q hr
      have hp := prime q hr
      have test : ∀ m : Fin 7, (2 ^ m.val - 1).Prime → 2 ^ m.val - 1 ∈ mersennes := by decide
      have eq : q = 2 ^ k q - 1 := by omega
      rw [eq] at hp ⊢
      exact test ⟨k q, by omega⟩ hp
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h1, hs⟩))
  have discard : (rows \ low).card ≤ high.card + 13 := by
    have h₁ := Finset.card_le_card discardSubset
    have h₂ := Finset.card_union_le (high ∪ small) mersennes
    have h₃ := Finset.card_union_le high small
    have h₄ : mersennes.card = 3 := by decide
    omega
  have data (q) (hq : q ∈ low) := Finset.mem_filter.mp hq
  have highSource (q) (hq : q ∈ low) : 31 < q := by
    have he := edges q (data q hq).1
    have hl := exponents q (data q hq).1
    have hqf := (data q hq).2.2
    have ht : (2:ℕ)^2 ≤ 2 ^ (k q) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hl
    nlinarith
  have goodTarget (q) (hq : q ∈ low) : (f q).Prime := by
    rcases targets q (data q hq).1 with h | h
    · have := (data q hq).2.2; omega
    · exact h.1
  let exits := low.filter (fun q => f q ∉ low)
  have boundLow : low.card ≤ 38 * exits.card :=
    dyadic_matching_bound low f k
      (fun q hq => ⟨prime q (data q hq).1, goodTarget q hq⟩)
      (fun q hq => ⟨highSource q hq, (data q hq).2.2⟩)
      (fun q hq => ⟨exponents q (data q hq).1, (data q hq).2.1⟩)
      (fun q hq => edges q (data q hq).1)
      (fun q hq s hs he => inj q (data q hq).1 s (data s hs).1
        (by have := (data q hq).2.2; omega) he)
  have boundExits : exits.card ≤ (rows \ low).card + terminal.card := by
    have hi : (exits.filter (fun q => f q ∈ rows)).card ≤ (rows \ low).card := by
      apply Finset.card_le_card_of_injOn f
      · intro q hq
        obtain ⟨he, hr⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_sdiff.mpr ⟨hr, (Finset.mem_filter.mp he).2⟩
      · intro q hq s hs he
        have h := data q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have h' := data s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
        exact inj q h.1 s h'.1 (by have := h.2.2; omega) he
    have ho : (exits.filter (fun q => f q ∉ rows)).card ≤ terminal.card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨he, hout⟩ := Finset.mem_filter.mp hq
      have h := data q (Finset.mem_filter.mp he).1
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1, by have := h.2.2; omega, hout⟩
    have eq := Finset.card_filter_add_card_filter_not (s:=exits) (fun q => f q ∈ rows)
    omega
  have eq := Finset.card_sdiff_add_card_eq_card (show low ⊆ rows from Finset.filter_subset _ _)
  omega

end Erdos1052.DyadicChains
