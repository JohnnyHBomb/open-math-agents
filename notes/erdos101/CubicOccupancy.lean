import MarkedTriples

/-! Collinearity bounds for the regular cubic configuration. -/

namespace MarkedTriples

open EuclideanGeometry
open scoped EuclideanGeometry

/-- Four distinct regular cubic points cannot lie on one line. -/
theorem regular_cubic_no_four (N : ℤ) :
    NonCollinearFor 4 {x | ∃ i : ℤ, 0 < i ∧ i < N ∧ x = regularCubicPoint N i} := by
  intro A hA hfinite hcard hcol
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxy, hxz, hxw, hyz, hyw, hzw⟩ :=
    (Set.three_lt_ncard_iff hfinite).mp (by omega)
  have hzline := hcol.mem_affineSpan_of_mem_of_ne hx hy hz hxy
  have hwline := hcol.mem_affineSpan_of_mem_of_ne hx hy hw hxy
  obtain ⟨a, ha, haN, rfl⟩ := hA hx
  obtain ⟨b, hb, hbN, rfl⟩ := hA hy
  obtain ⟨c, hc, hcN, rfl⟩ := hA hz
  obtain ⟨d, hd, hdN, rfl⟩ := hA hw
  have hcd := regular_secant_unique ha haN hb hbN hc hcN hd hdN
    (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h))
    (fun h => hyz (congrArg _ h)) (fun h => hxw (congrArg _ h))
    (fun h => hyw (congrArg _ h)) hzline hwline
  exact hzw (congrArg _ hcd)

/-- Adjoining one point to a set with no four collinear points leaves no five collinear. -/
theorem no_five_insert_of_no_four {S : Set ℝ²} (hS : NonCollinearFor 4 S) (x : ℝ²) :
    NonCollinearFor 5 (insert x S) := by
  classical
  intro A hA hfinite hcard hcol
  have lower : 4 ≤ (A \ {x}).ncard := by
    simpa [hcard] using Set.pred_ncard_le_ncard_sdiff_singleton A x
  obtain ⟨T, hT, hfour⟩ := Set.exists_subset_card_eq lower
  have hTA : T ⊆ A := fun _ ht => (hT ht).1
  apply hS T (fun t ht => ?_) (hfinite.subset hTA) hfour (hcol.subset hTA)
  exact (hA (hTA ht)).resolve_left (fun h => (hT ht).2 h)

end MarkedTriples
