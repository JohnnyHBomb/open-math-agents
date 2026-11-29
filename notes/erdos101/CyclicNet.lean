import MarkedTriples

namespace MarkedTriples

open EuclideanGeometry
open scoped EuclideanGeometry

/-- Three residue classes of cubic points form a cyclic three-net of every positive order:
the red-blue line contains the green point precisely at the indicated modular index. -/
theorem cyclic_net_incidence {m i j k : ℤ}
    (hi : 0 ≤ i) (him : i < m) (hj : 0 ≤ j) (hjm : j < m) (hk : 0 ≤ k) (hkm : k < m) :
    regularCubicPoint (7 * m) (7 * k + 4) ∈ line[ℝ,
      regularCubicPoint (7 * m) (7 * i + 1), regularCubicPoint (7 * m) (7 * j + 2)] ↔
      m ∣ i + j + k + 1 := by
  rw [regular_cubic_chord (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [show 7*i+1+(7*j+2)+(7*k+4) = 7*(i+j+k+1) by ring]
  exact Int.mul_dvd_mul_iff_left (by decide : (7 : ℤ) ≠ 0)

/-- Each choice of red and blue indices completes in exactly one green index. -/
theorem cyclic_net_completes {m i j : ℤ}
    (hi : 0 ≤ i) (him : i < m) (hj : 0 ≤ j) (hjm : j < m) :
    ∃! k : ℤ, 0 ≤ k ∧ k < m ∧
      regularCubicPoint (7*m) (7*k+4) ∈ line[ℝ,
        regularCubicPoint (7*m) (7*i+1), regularCubicPoint (7*m) (7*j+2)] := by
  let t := - (i+j+1)
  have hm : 0 < m := by omega
  have hn := Int.emod_nonneg t hm.ne'
  have hl := Int.emod_lt_of_pos t hm
  have valid : m ∣ i+j+(t % m)+1 := by
    have hu := Int.emod_add_mul_ediv t m
    refine ⟨-(t / m),?_⟩
    dsimp [t] at *
    linear_combination hu
  refine ⟨t % m, ⟨hn,hl,(cyclic_net_incidence hi him hj hjm hn hl).mpr valid⟩,?_⟩
  rintro k ⟨hk,hkm,hL⟩
  have kd := (cyclic_net_incidence hi him hj hjm hk hkm).mp hL
  have d : m ∣ k - t % m := by
    have hd := dvd_sub kd valid
    rwa [show (i+j+k+1)-(i+j+t%m+1) = k - t % m by ring] at hd
  have eqmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  simpa [Int.emod_eq_of_lt hk hkm, Int.emod_eq_of_lt hn hl] using eqmod

/-- Move along a chosen line while avoiding all the other secants of a finite set. -/
theorem move_on_one_secant {a b : ℝ²} (hne : a ≠ b) (S : Finset ℝ²) :
    ∃ x ∈ line[ℝ,a,b], x ∉ S ∧ ∀ p ∈ S, ∀ q ∈ S,
      x ∈ line[ℝ,p,q] → line[ℝ,p,q] = line[ℝ,a,b] := by
  classical
  let L := line[ℝ,a,b]
  let bad (e : ℝ² × ℝ²) : Set ℝ² :=
    if line[ℝ,e.1,e.2] = L then ∅ else (L : Set ℝ²) ∩ (line[ℝ,e.1,e.2] : Set ℝ²)
  have finite (e : ℝ² × ℝ²) : (bad e).Finite := by
    dsimp [bad]
    split_ifs with h
    · exact Set.finite_empty
    · apply Set.Subsingleton.finite
      intro u hu v hv
      by_contra neq
      exact h ((affineSpan_pair_eq_of_mem_of_mem_of_ne hu.2 hv.2 neq).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hu.1 hv.1 neq))
  have avoid := S.finite_toSet.union ((S.product S).finite_toSet.biUnion (fun e _ => finite e))
  have inf := Set.infinite_range_of_injective (AffineMap.lineMap_injective ℝ hne)
  obtain ⟨x, ⟨t,rfl⟩, hx⟩ := inf.exists_notMem_finite avoid
  have onL := AffineMap.lineMap_mem_affineSpan_pair t a b
  refine ⟨_,onL,fun q => hx (Or.inl q),?_⟩
  intro p hp q hq on
  by_contra nh
  apply hx
  right
  apply Set.mem_iUnion₂.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩
  simpa [bad, L, nh] using (show _ ∈ (L : Set ℝ²) ∩ (line[ℝ,p,q] : Set ℝ²) from ⟨onL,on⟩)

/-- Displacing one red point on a chosen rainbow line preserves all other red rows,
and leaves just the chosen blue column on the displaced row. -/
theorem displace_rainbow {ι : Type} [Fintype ι] [DecidableEq ι]
    (R B G : ι → ℝ²) (i₀ j₀ : ι) (rb : R i₀ ≠ B j₀) (bg : ∀ j k, B j ≠ G k)
    (complete : ∀ i j, ∃ k, G k ∈ line[ℝ,R i,B j])
    (single : ∀ j, B j ∈ line[ℝ,R i₀,B j₀] → j = j₀) :
    ∃ x ∈ line[ℝ,R i₀,B j₀], (∀ i, x ≠ R i ∧ x ≠ B i ∧ x ≠ G i) ∧
      ∀ i j, (∃ k, G k ∈ line[ℝ,if i = i₀ then x else R i,B j]) ↔ i ≠ i₀ ∨ j = j₀ := by
  classical
  let S := (Finset.univ.image R ∪ Finset.univ.image B) ∪ Finset.univ.image G
  have rmem (i : ι) : R i ∈ S := by simp [S]
  have bmem (i : ι) : B i ∈ S := by simp [S]
  have gmem (i : ι) : G i ∈ S := by simp [S]
  obtain ⟨x,hL,hS,havoid⟩ := move_on_one_secant rb S
  refine ⟨x,hL,fun i => ⟨fun eq => hS (eq ▸ rmem i),fun eq => hS (eq ▸ bmem i),
    fun eq => hS (eq ▸ gmem i)⟩,?_⟩
  intro i j
  by_cases e : i = i₀
  · subst i
    rw [if_pos rfl, or_iff_right (by simp : ¬ i₀ ≠ i₀)]
    constructor
    · rintro ⟨k,hk⟩
      have lineEq := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (right_mem_affineSpan_pair ℝ x (B j)) hk (bg j k)
      have on : x ∈ line[ℝ,B j,G k] := lineEq ▸ left_mem_affineSpan_pair ℝ x (B j)
      have target := havoid _ (bmem j) _ (gmem k) on
      apply single j
      rw [← target]
      exact left_mem_affineSpan_pair ..
    · rintro rfl
      obtain ⟨k,hk⟩ := complete i₀ j
      refine ⟨k,?_⟩
      have nxb : x ≠ B j := fun eq => hS (eq ▸ bmem j)
      rwa [affineSpan_pair_eq_of_mem_of_mem_of_ne hL (right_mem_affineSpan_pair ℝ (R i₀) (B j)) nxb]
  · simpa [e] using complete i j

noncomputable def netPoint (m : ℕ) (c : ℤ) (i : Fin m) : ℝ² :=
  regularCubicPoint (7*(m : ℤ)) (7*(i.val : ℤ)+c)

lemma label_bounds {m : ℕ} {c : ℤ} (i : Fin m) (h : 0 < c) (hc : c < 7) :
    0 < 7*(i.val : ℤ)+c ∧ 7*(i.val : ℤ)+c < 7*(m : ℤ) := by
  have hi := i.isLt
  omega

theorem netPoint_injective {m : ℕ} {c d : ℤ} (i j : Fin m)
    (hc : 0 < c) (hc' : c < 7) (hd : 0 < d) (hd' : d < 7) (eq : netPoint m c i = netPoint m d j) :
    i = j ∧ c = d := by
  obtain ⟨x,x'⟩ := label_bounds i hc hc'
  obtain ⟨y,y'⟩ := label_bounds j hd hd'
  have idx := regular_point_inj x x' y y' eq
  exact ⟨Fin.ext (by omega),by omega⟩

lemma complete_row {m : ℕ} (i j : Fin m) :
    ∃ k : Fin m, netPoint m 4 k ∈ line[ℝ,netPoint m 1 i,netPoint m 2 j] := by
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨k,⟨h0,h1,on⟩,_⟩ := cyclic_net_completes (m := (m : ℤ)) (i := (i.val : ℤ))
    (j := (j.val : ℤ)) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨k.toNat,by omega⟩,?_⟩
  simpa [netPoint, Int.toNat_of_nonneg h0] using on

/-- On the cyclic configuration, a red-blue line contains just one blue point. -/
theorem one_blue_on_secant {m : ℕ} (i j k : Fin m)
    (on : netPoint m 2 k ∈ line[ℝ,netPoint m 1 i,netPoint m 2 j]) : k = j := by
  by_contra hn
  obtain ⟨x,x'⟩ := label_bounds (c:=1) i (by decide) (by decide)
  obtain ⟨y,y'⟩ := label_bounds (c:=2) j (by decide) (by decide)
  obtain ⟨z,z'⟩ := label_bounds (c:=2) k (by decide) (by decide)
  have neq : k.val ≠ j.val := fun e => hn (Fin.ext e)
  have hd := (regular_cubic_chord x x' y y' z z' (by omega) (by omega) (by omega)).mp on
  have d : (7:ℤ) ∣ 7*(i.val:ℤ)+1+(7*(j.val:ℤ)+2)+(7*(k.val:ℤ)+2) :=
    dvd_trans (dvd_mul_right 7 (m:ℤ)) hd
  omega

/-- On the cyclic configuration, a red-blue line contains just one red point. -/
theorem one_red_on_secant {m : ℕ} (i j k : Fin m)
    (on : netPoint m 1 k ∈ line[ℝ,netPoint m 1 i,netPoint m 2 j]) : k = i := by
  by_contra hn
  obtain ⟨x,x'⟩ := label_bounds (c:=1) i (by decide) (by decide)
  obtain ⟨y,y'⟩ := label_bounds (c:=2) j (by decide) (by decide)
  obtain ⟨z,z'⟩ := label_bounds (c:=1) k (by decide) (by decide)
  have neq : k.val ≠ i.val := fun e => hn (Fin.ext e)
  have hd := (regular_cubic_chord x x' y y' z z' (by omega) (by omega) (by omega)).mp on
  have d : (7:ℤ) ∣ 7*(i.val:ℤ)+1+(7*(j.val:ℤ)+2)+(7*(k.val:ℤ)+1) :=
    dvd_trans (dvd_mul_right 7 (m:ℤ)) hd
  omega

/-- An explicit construction at every order with precisely the non-displaced rows and a
single column of the displaced row retaining a rainbow triple. -/
theorem perturbed_cyclic_incidence {m : ℕ} (i₀ j₀ : Fin m) :
    ∃ x ∈ line[ℝ,netPoint m 1 i₀,netPoint m 2 j₀], (∀ i, x ≠ netPoint m 1 i ∧ x ≠ netPoint m 2 i ∧ x ≠ netPoint m 4 i) ∧
      ∀ i j, (∃ k, netPoint m 4 k ∈ line[ℝ,if i = i₀ then x else netPoint m 1 i, netPoint m 2 j]) ↔
        i ≠ i₀ ∨ j = j₀ := by
  apply displace_rainbow _ _ _ i₀ j₀
  · intro eq
    have bad := (netPoint_injective i₀ j₀ (by decide) (by decide) (by decide) (by decide) eq).2
    omega
  · intro j k eq
    have bad := (netPoint_injective j k (by decide) (by decide) (by decide) (by decide) eq).2
    omega
  · exact complete_row
  · exact fun j h => one_blue_on_secant i₀ j₀ j h

end MarkedTriples
