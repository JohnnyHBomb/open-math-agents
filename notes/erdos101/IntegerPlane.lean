import Mathlib
import FormalConjecturesForMathlib.Geometry.«2d»

namespace IntegerPlane
open EuclideanGeometry

noncomputable def point (p : ℤ × ℤ) : ℝ² :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

def det (p q r : ℤ × ℤ) : ℤ :=
  (r.1-p.1)*(q.2-p.2) - (r.2-p.2)*(q.1-p.1)

theorem point_injective : Function.Injective point := by
  intro p q h
  have a := congrArg (fun v : ℝ² => v 0) h
  have b := congrArg (fun v : ℝ² => v 1) h
  change (p.1 : ℝ) = q.1 at a
  change (p.2 : ℝ) = q.2 at b
  exact Prod.ext (by exact_mod_cast a) (by exact_mod_cast b)

theorem mem_line {p q : ℤ × ℤ} (hne : p ≠ q) (r : ℤ × ℤ) :
    point r ∈ line[ℝ,point p,point q] ↔ det p q r = 0 := by
  let a := point p
  let b := point q
  let c := point r
  have geom : c ∈ line[ℝ,a,b] ↔ (c 0-a 0)*(b 1-a 1) - (c 1-a 1)*(b 0-a 0) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t,ht⟩
      rw [← ht]
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro h
      by_cases nx : b 0-a 0 = 0
      · have ny : b 1-a 1 ≠ 0 := by
          intro z
          apply hne
          apply point_injective
          ext k
          fin_cases k
          · exact (sub_eq_zero.mp nx).symm
          · exact (sub_eq_zero.mp z).symm
        refine ⟨(c 1-a 1)/(b 1-a 1),?_⟩
        ext k
        fin_cases k
        · change (c 1-a 1)/(b 1-a 1)*(b 0-a 0)+a 0 = c 0
          field_simp [ny]
          linear_combination -h
        · change (c 1-a 1)/(b 1-a 1)*(b 1-a 1)+a 1 = c 1
          rw [div_mul_cancel₀ _ ny]
          ring
      · refine ⟨(c 0-a 0)/(b 0-a 0),?_⟩
        ext k
        fin_cases k
        · change (c 0-a 0)/(b 0-a 0)*(b 0-a 0)+a 0 = c 0
          rw [div_mul_cancel₀ _ nx]
          ring
        · change (c 0-a 0)/(b 0-a 0)*(b 1-a 1)+a 1 = c 1
          field_simp [nx]
          linear_combination h
  rw [geom]
  change ((r.1:ℝ)-p.1)*(q.2-p.2)-((r.2:ℝ)-p.2)*(q.1-p.1)=0 ↔ _
  unfold det
  norm_cast

end IntegerPlane
