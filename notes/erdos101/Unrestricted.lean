import Sharpness

namespace MarkedTriples
open EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- An arrangement with at least t marked rainbow lines and a red-blue pair
whose line contains no green point. All three color classes have size m, with unrestricted collinearities. -/
def HasMissingGreen (m t : ℕ) : Prop :=
  ∃ (R B G : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)),
    R.card = m ∧ B.card = m ∧ G.card = m ∧
    Disjoint R B ∧ Disjoint R G ∧ Disjoint B G ∧
    t ≤ T.card ∧
    (∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B ∧ e.2.2 ∈ G ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1]) ∧
    ((T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) ∧
    ∃ p ∈ R, ∃ q ∈ B, ∀ s ∈ G, s ∉ line[ℝ,p,q]

/-- The exact largest number of distinct marked rainbow lines compatible with a missing
red-blue pair is m(m−1)+1 for every m ≥ 2. -/
theorem missing_green_iff {m t : ℕ} (hm : 2 ≤ m) :
    HasMissingGreen m t ↔ t ≤ (m-1)*m+1 := by
  classical
  constructor
  · rintro ⟨R,B,G,T,r,b,g,rb,rg,bg,many,marks,inj,p,hp,q,hq,missing⟩
    by_contra ht
    have id : (m-1)*m + m = m^2 := by
      calc
        _ = (m-1+1)*m := by ring
        _ = m^2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; ring
    have enough : m^2 ≤ T.card+(m-2) := by omega
    have balanced := every_pair_balanced r b g rb rg bg T marks inj enough
      (by omega : m-2+1 < m) p hp q hq
    have positive : 0 < (R.filter (fun s => s ∈ line[ℝ,p,q])).card := Finset.card_pos.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp,left_mem_affineSpan_pair ..⟩⟩
    have exists_green := Finset.card_pos.mp (positive.trans_eq (balanced.1.trans balanced.2))
    obtain ⟨s,hs⟩ := exists_green
    exact missing s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
  · intro ht
    obtain ⟨R,B,G,T,r,b,g,rb,rg,bg,cap,card,marks,inj,miss⟩ := completion_threshold_sharp hm
    exact ⟨R,B,G,T,r,b,g,rb,rg,bg,ht.trans_eq card.symm,marks,inj,miss⟩

/-- The red-blue pairs lying on one carrier can contribute at most one distinct mark. -/
theorem carrier_count_bound {R B : Finset ℝ²} (rb : Disjoint R B)
    (T : Finset (ℝ² × ℝ² × ℝ²)) (colors : ∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B)
    (inj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) (p q : ℝ²) :
    T.card + (R.filter (· ∈ line[ℝ,p,q])).card * (B.filter (· ∈ line[ℝ,p,q])).card ≤
      R.card * B.card + 1 := by
  classical
  let L := line[ℝ,p,q]
  let U := (R.filter (· ∈ L)) ×ˢ (B.filter (· ∈ L))
  let P := R ×ˢ B
  let on := fun e : ℝ² × ℝ² × ℝ² => line[ℝ,e.1,e.2.1] = L
  have sub : U ⊆ P := Finset.product_subset_product (Finset.filter_subset ..) (Finset.filter_subset ..)
  have single : (T.filter on).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨at', al⟩ := Finset.mem_filter.mp ha
    obtain ⟨bt', bl⟩ := Finset.mem_filter.mp hb
    exact inj at' bt' (al.trans bl.symm)
  have other : (T.filter (fun e => ¬on e)).card ≤ (P \ U).card := by
    apply Finset.card_le_card_of_injOn (fun e => (e.1,e.2.1))
    · intro e he
      obtain ⟨et, off⟩ := Finset.mem_filter.mp he
      obtain ⟨er,eb⟩ := colors e et
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨er,eb⟩,?_⟩
      intro eu
      obtain ⟨r,b⟩ := Finset.mem_product.mp eu
      exact off (affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp r).2
        (Finset.mem_filter.mp b).2 (fun h => Finset.disjoint_left.mp rb er (h ▸ eb)))
    · intro a ha b hb pair
      apply inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      exact congrArg (fun xy : ℝ² × ℝ² => line[ℝ,xy.1,xy.2]) pair
  rw [Finset.card_sdiff_of_subset sub] at other
  have part := Finset.card_filter_add_card_filter_not (s := T) on
  have size := Finset.card_le_card sub
  have bound : T.card + U.card ≤ P.card + 1 := by omega
  simpa [U,P,L] using bound

/-- Nonunique green completion at the near-completion threshold needs at least five points per color. -/
theorem five_le_of_two_greens {m h : ℕ} {R B G : Finset ℝ²}
    (r : R.card = m) (b : B.card = m) (g : G.card = m)
    (rb : Disjoint R B) (rg : Disjoint R G) (bg : Disjoint B G)
    (T : Finset (ℝ² × ℝ² × ℝ²))
    (marks : ∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B ∧ e.2.2 ∈ G ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (inj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (enough : m^2 ≤ T.card + h) (small : h+1 < m)
    (p : ℝ²) (hp : p ∈ R) (q : ℝ²) (hq : q ∈ B)
    (two : 2 ≤ (G.filter (· ∈ line[ℝ,p,q])).card) : 5 ≤ m := by
  obtain ⟨a,c⟩ := every_pair_balanced r b g rb rg bg T marks inj enough small p hp q hq
  have bound := carrier_count_bound rb T (fun e he => ⟨(marks e he).1,(marks e he).2.1⟩) inj p q
  rw [r,b,a,c] at bound
  rw [pow_two] at enough
  have four := Nat.mul_le_mul two two
  omega

end MarkedTriples
