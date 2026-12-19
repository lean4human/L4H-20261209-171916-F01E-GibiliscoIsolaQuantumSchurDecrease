import Positivity

open Set MeasureTheory intervalIntegral
open scoped BigOperators

namespace GI

lemma hessian_integral (p x y : ℝ) (hp : 1<p) (hx : 0<x) (hy : 0<y) :
    gibiliscoIsola42Hessian p x y =
      (p-1)*(∫ u in (0:ℝ)..1, (u*x+(1-u)*y)^(p-2)) := by
  by_cases he : x=y
  · subst y
    simp only [gibiliscoIsola42Hessian]
    have h : (fun u : ℝ => (u*x+(1-u)*x)^(p-2)) = fun _ => x^(p-2) := by
      funext u
      congr 1
      ring
    rw [h,intervalIntegral.integral_const]
    simp
  · have hn : x-y≠0 := sub_ne_zero.mpr he
    have h : (fun u : ℝ => (u*x+(1-u)*y)^(p-2)) =
        fun u => ((x-y)*u+y)^(p-2) := by
      funext u
      congr 1
      ring
    rw [h,intervalIntegral.integral_comp_mul_add (fun v : ℝ => v^(p-2)) hn y]
    simp only [mul_zero,zero_add,mul_one,sub_add_cancel]
    rw [integral_rpow (Or.inl (by linarith : -1 < p-2))]
    simp only [gibiliscoIsola42Hessian,ite_eq_right he,smul_eq_mul]
    rw [show p-2+1=p-1 by ring]
    field_simp [hn,sub_ne_zero.mpr hp.ne']
    rfl

end GI
