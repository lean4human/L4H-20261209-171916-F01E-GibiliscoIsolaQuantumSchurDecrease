import HessianIntegral

open Set

namespace GI

lemma convex_negative_power (r : ℝ) (hr : r<0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x^r) := by
  apply (strictConvexOn_of_deriv2_pos (convex_Ioi 0) _ ?_).convexOn
  · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  · intro x hx
    rw [interior_Ioi] at hx
    rw [Function.iterate_succ_apply',Function.iterate_one,Real.deriv_rpow_const']
    rw [deriv_const_mul_field,Real.deriv_rpow_const]
    exact mul_pos_of_neg_of_neg hr (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hx _))

lemma negative_power_antitone (r : ℝ) (hr : r<0) :
    AntitoneOn (fun x : ℝ => x^r) (Ioi 0) := by
  intro a ha b hb hab
  exact Real.rpow_le_rpow_of_nonpos ha hab hr.le

end GI
