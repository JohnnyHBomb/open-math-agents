import CyclicNet
import CubicCapture
import CubicOccupancy
import ChartFree

/-! Exact sharpness of the near-complete threshold for every color-class size at least two. -/

namespace MarkedTriples
open EuclideanGeometry
open scoped EuclideanGeometry

private lemma color_card {m : ℕ} {f : Fin m → ℝ²} (inj : Function.Injective f) :
    (Finset.univ.image f).card = m := by
  classical
  rw [Finset.card_image_of_injective _ inj]
  simp

private lemma colors_disjoint {m : ℕ} {f g : Fin m → ℝ²} (ne : ∀ i j, f i ≠ g j) :
    Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
  classical
  apply Finset.disjoint_left.mpr
  rintro t ht hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hu
  exact ne i j eq.symm

/-- For every m ≥ 2 there are three disjoint m-point sets in the real plane with no five
collinear and m(m−1)+1 marked triples on distinct lines, but an incomplete red-blue pair. -/
theorem completion_threshold_sharp_with_capture {m : ℕ} (hm : 2 ≤ m) :
    ∃ (R B G : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)),
      R.card = m ∧ B.card = m ∧ G.card = m ∧
      Disjoint R B ∧ Disjoint R G ∧ Disjoint B G ∧
      NonCollinearFor 5 ((R ∪ B ∪ G : Finset ℝ²) : Set ℝ²) ∧
      T.card = (m-1)*m+1 ∧
      (∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B ∧ e.2.2 ∈ G ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1]) ∧
      ((T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) ∧
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
        (R ∪ B ∪ G).card - 1 ≤ ((R ∪ B ∪ G).filter (fun p => MvPolynomial.eval (fun j => p j) F = 0)).card) ∧
      ∃ r ∈ R, ∃ b ∈ B, ∀ g ∈ G, g ∉ line[ℝ,r,b] := by
  classical
  let o : Fin m := ⟨0,by omega⟩
  let one : Fin m := ⟨1,by omega⟩
  have diff : one ≠ o := by simp [one,o]
  obtain ⟨x,hL,hx,pattern⟩ := perturbed_cyclic_incidence o o
  let r (i : Fin m) := if i = o then x else netPoint m 1 i
  let b := netPoint m 2
  let g := netPoint m 4
  let selected := insert (o,o) ((Finset.univ.erase o).product (Finset.univ : Finset (Fin m)))
  have sel (u : Fin m × Fin m) : u ∈ selected ↔ u.1 ≠ o ∨ u.2 = o := by
    simp [selected, Prod.ext_iff]
    tauto
  have old (u : Fin m × Fin m) (hu : u ∈ selected) :
      line[ℝ,r u.1,b u.2] = line[ℝ,netPoint m 1 u.1,b u.2] := by
    rcases (sel u).mp hu with h|h
    · simp [r,h]
    · by_cases e : u.1 = o
      · simp only [r,e,h,if_pos rfl]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hL
          (right_mem_affineSpan_pair ℝ _ _) (hx o).2.1
      · simp [r,e]
  let k (u : Fin m × Fin m) := Classical.choose (complete_row u.1 u.2)
  let triple (u : Fin m × Fin m) : ℝ² × ℝ² × ℝ² := (r u.1,b u.2,g (k u))
  have rinj : Function.Injective r := by
    intro i j eq
    by_cases hi : i = o <;> by_cases hj : j = o
    · exact hi.trans hj.symm
    · exact ((hx j).1 (by simpa [r,hi,hj] using eq)).elim
    · exact ((hx i).1 (by simpa [r,hi,hj] using eq.symm)).elim
    · apply (netPoint_injective i j (c:=1) (d:=1) (by decide) (by decide) (by decide) (by decide) _).1
      simpa [r,hi,hj] using eq
  have binj : Function.Injective b := fun i j eq =>
    (netPoint_injective i j (c:=2) (d:=2) (by decide) (by decide) (by decide) (by decide) eq).1
  have ginj : Function.Injective g := fun i j eq =>
    (netPoint_injective i j (c:=4) (d:=4) (by decide) (by decide) (by decide) (by decide) eq).1
  have sep {c d : ℤ} (hc : 0<c) (hc' : c<7) (hd : 0<d) (hd' : d<7) (neq : c ≠ d)
      (i j : Fin m) : netPoint m c i ≠ netPoint m d j :=
    fun eq => neq (netPoint_injective i j hc hc' hd hd' eq).2
  have rb (i j : Fin m) : r i ≠ b j := by
    by_cases hi : i = o
    · simpa [r,hi,b] using (hx j).2.1
    · simpa [r,hi,b] using sep (c:=1) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) i j
  have rg (i j : Fin m) : r i ≠ g j := by
    by_cases hi : i = o
    · simpa [r,hi,g] using (hx j).2.2
    · simpa [r,hi,g] using sep (c:=1) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) i j
  have ti : Function.Injective triple := by
    intro u v eq
    exact Prod.ext (rinj (congrArg Prod.fst eq)) (binj (congrArg (fun t : ℝ² × ℝ² × ℝ² => t.2.1) eq))
  have sub : (↑(Finset.univ.image r ∪ Finset.univ.image b ∪ Finset.univ.image g) : Set ℝ²) ⊆
      insert x {v | ∃ t : ℤ, 0 < t ∧ t < 7*(m:ℤ) ∧ v = regularCubicPoint (7*(m:ℤ)) t} := by
    have mem (i : Fin m) (c : ℤ) (lo : 0<c) (hi : c<7) :
        netPoint m c i ∈ {v | ∃ t : ℤ, 0<t ∧ t<7*(m:ℤ) ∧ v=regularCubicPoint (7*(m:ℤ)) t} :=
      ⟨_,(label_bounds i lo hi).1,(label_bounds i lo hi).2,rfl⟩
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        by_cases e : i=o
        · simp [r,e]
        · exact Or.inr (by simpa [r,e] using mem i 1 (by decide) (by decide))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact Or.inr (mem i 2 (by decide) (by decide))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (mem i 4 (by decide) (by decide))
  refine ⟨_,_,_,selected.image triple,color_card rinj,color_card binj,color_card ginj,
    colors_disjoint rb, colors_disjoint rg, colors_disjoint (sep (c:=2) (d:=4)
      (by decide) (by decide) (by decide) (by decide) (by decide)),
    NonCollinearFor.subset sub (no_five_insert_of_no_four (regular_cubic_no_four _) x),?_,?_,?_,
    cubic_capture_of_displacement _ x _ sub,?_⟩
  · rw [Finset.card_image_of_injective _ ti]
    dsimp only [selected]
    rw [Finset.card_insert_of_notMem (by simp), Finset.product_eq_sprod, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    change g (k u) ∈ line[ℝ,r u.1,b u.2]
    rw [old u hu]
    exact Classical.choose_spec (complete_row u.1 u.2)
  · intro s hs t ht eq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    change line[ℝ,r u.1,b u.2] = line[ℝ,r v.1,b v.2] at eq
    rw [old u hu,old v hv] at eq
    apply congrArg triple
    apply Prod.ext
    · exact one_red_on_secant v.1 v.2 u.1 (eq ▸ left_mem_affineSpan_pair ℝ _ _)
    · exact one_blue_on_secant v.1 v.2 u.2 (eq ▸ right_mem_affineSpan_pair ℝ _ _)
  · refine ⟨r o,Finset.mem_image_of_mem _ (Finset.mem_univ _),b one,
      Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    intro v hv bad
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact ((pattern o one).mp ⟨j,bad⟩).elim (fun h => h rfl) diff

theorem completion_threshold_sharp {m : ℕ} (hm : 2 ≤ m) :
    ∃ (R B G : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)),
      R.card = m ∧ B.card = m ∧ G.card = m ∧
      Disjoint R B ∧ Disjoint R G ∧ Disjoint B G ∧
      NonCollinearFor 5 ((R ∪ B ∪ G : Finset ℝ²) : Set ℝ²) ∧
      T.card = (m-1)*m+1 ∧
      (∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B ∧ e.2.2 ∈ G ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1]) ∧
      ((T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) ∧
      ∃ r ∈ R, ∃ b ∈ B, ∀ g ∈ G, g ∉ line[ℝ,r,b] := by
  obtain ⟨R,B,G,T,r,b,g,rb,rg,bg,cap,card,marks,inj,_,miss⟩ := completion_threshold_sharp_with_capture hm
  exact ⟨R,B,G,T,r,b,g,rb,rg,bg,cap,card,marks,inj,miss⟩

/-- An arrangement with at least t marked rainbow lines and a red-blue pair
whose line contains no green point. All three color classes have size m. -/
def HasIncompleteArrangement (m t : ℕ) : Prop :=
  ∃ (R B G : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)),
    R.card = m ∧ B.card = m ∧ G.card = m ∧
    Disjoint R B ∧ Disjoint R G ∧ Disjoint B G ∧
    NonCollinearFor 5 ((R ∪ B ∪ G : Finset ℝ²) : Set ℝ²) ∧ t ≤ T.card ∧
    (∀ e ∈ T, e.1 ∈ R ∧ e.2.1 ∈ B ∧ e.2.2 ∈ G ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1]) ∧
    ((T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) ∧
    ∃ p ∈ R, ∃ q ∈ B, ∀ s ∈ G, s ∉ line[ℝ,p,q]

/-- The exact largest number of distinct marked rainbow lines compatible with a missing
red-blue pair is m(m−1)+1 for every m ≥ 2. -/
theorem incomplete_arrangement_iff {m t : ℕ} (hm : 2 ≤ m) :
    HasIncompleteArrangement m t ↔ t ≤ (m-1)*m+1 := by
  classical
  constructor
  · rintro ⟨R,B,G,T,r,b,g,rb,rg,bg,cap,many,marks,inj,p,hp,q,hq,missing⟩
    by_contra ht
    have id : (m-1)*m + m = m^2 := by
      calc
        _ = (m-1+1)*m := by ring
        _ = m^2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; ring
    have enough : m^2 ≤ T.card+(m-2) := by omega
    have completed := every_pair_completes r b g rb rg bg cap T marks inj enough
      (by omega : m-2+1 < m) p hp q hq
    have exists_green := Finset.card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one completed.2.2.symm)
    obtain ⟨s,hs⟩ := exists_green
    exact missing s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
  · intro ht
    obtain ⟨R,B,G,T,r,b,g,rb,rg,bg,cap,card,marks,inj,miss⟩ := completion_threshold_sharp hm
    exact ⟨R,B,G,T,r,b,g,rb,rg,bg,cap,ht.trans_eq card.symm,marks,inj,miss⟩

end MarkedTriples
