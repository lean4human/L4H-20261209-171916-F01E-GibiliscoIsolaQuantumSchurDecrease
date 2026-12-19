import HessianConvex

open Set MeasureTheory intervalIntegral
namespace GI

lemma integrated_geometric_bound (f g h : ℝ→ℝ) (α β : ℝ)
    (hα : 0≤α) (hβ : 0≤β) (hs : α+β=1)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1)
    (hfp : ∀ u ∈ Icc (0:ℝ) 1, 0≤f u) (hgp : ∀ u ∈ Icc (0:ℝ) 1, 0≤g u)
    (hF : 0 < ∫ u in (0:ℝ)..1, f u) (hG : 0 < ∫ u in (0:ℝ)..1, g u)
    (hpoint : ∀ u ∈ Icc (0:ℝ) 1, h u ≤ (f u)^α*(g u)^β) :
    (∫ u in (0:ℝ)..1, h u) ≤ (∫ u in (0:ℝ)..1, f u)^α * (∫ u in (0:ℝ)..1, g u)^β := by
  let A := ∫ u in (0:ℝ)..1, f u
  let B := ∫ u in (0:ℝ)..1, g u
  let C := A^α*B^β
  have hA : 0<A := hF
  have hB : 0<B := hG
  have hC : 0<C := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hpoint' (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      h u/C ≤ α*(f u/A)+β*(g u/B) := by
    have h1 := Real.geom_mean_le_arith_mean2_weighted hα hβ
      (div_nonneg (hfp u hu) hA.le) (div_nonneg (hgp u hu) hB.le) hs
    rw [Real.div_rpow (hfp u hu) hA.le, Real.div_rpow (hgp u hu) hB.le,
      div_mul_div_comm] at h1
    exact (div_le_div_of_nonneg_right (hpoint u hu) hC.le).trans h1
  have hi : (∫ u in (0:ℝ)..1, h u/C) ≤ ∫ u in (0:ℝ)..1, α*(f u/A)+β*(g u/B) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact hh.div_const _
    · exact ((hf.div_const A).const_mul α).add ((hg.div_const B).const_mul β)
    · exact hpoint'
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div,intervalIntegral.integral_div] at hi
  · change (∫ u in (0:ℝ)..1, h u)/C ≤ α*(A/A)+β*(B/B) at hi
    rw [div_self hA.ne',div_self hB.ne',mul_one,mul_one,hs] at hi
    exact (div_le_one hC).1 hi
  · exact (hf.div_const _).const_mul _
  · exact (hg.div_const _).const_mul _

end GI
