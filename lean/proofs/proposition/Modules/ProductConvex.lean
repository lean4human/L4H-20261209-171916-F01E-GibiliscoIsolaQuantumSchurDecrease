import HessianLogConvex

namespace GI

lemma scaledHessian_pos (p a b : ℝ) (hp : 1<p) (ha : 0<a) (hb : 0<b) :
    0<scaledHessian p a b :=
  hessian_pos p _ _ hp (mul_pos (by linarith) (Real.rpow_pos_of_pos ha _))
    (mul_pos (by linarith) (Real.rpow_pos_of_pos hb _))

theorem hessian_product_convex (p a b c d A B C D α β : ℝ)
    (hp : 1<p) (hp' : p<2) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (hα : 0≤α) (hβ : 0≤β) (hαβ : α+β=1) :
    scaledHessian p (α*a+β*c) (α*b+β*d) *
      scaledHessian p (α*A+β*C) (α*B+β*D) ≤
    α*(scaledHessian p a b*scaledHessian p A B)+
      β*(scaledHessian p c d*scaledHessian p C D) := by
  have h1 := scaled_hessian_logconvex p a b c d α β hp hp' ha hb hc hd hα hβ hαβ
  have h2 := scaled_hessian_logconvex p A B C D α β hp hp' hA hB hC hD hα hβ hαβ
  let f := scaledHessian p a b
  let g := scaledHessian p c d
  let F := scaledHessian p A B
  let G := scaledHessian p C D
  have hf : 0<f := scaledHessian_pos p a b hp ha hb
  have hg : 0<g := scaledHessian_pos p c d hp hc hd
  have hF : 0<F := scaledHessian_pos p A B hp hA hB
  have hG : 0<G := scaledHessian_pos p C D hp hC hD
  have h3 := mul_le_mul h1 h2
    (scaledHessian_pos p _ _ hp (positive_mix A C α β hA hC hα hβ hαβ)
      (positive_mix B D α β hB hD hα hβ hαβ)).le
    (mul_nonneg (Real.rpow_nonneg hf.le _) (Real.rpow_nonneg hg.le _))
  change _ ≤ f^α*g^β*(F^α*G^β) at h3
  have he : f^α*g^β*(F^α*G^β)=(f*F)^α*(g*G)^β := by
    rw [Real.mul_rpow hf.le hF.le,Real.mul_rpow hg.le hG.le]
    ring
  rw [he] at h3
  exact h3.trans (Real.geom_mean_le_arith_mean2_weighted hα hβ
    (mul_nonneg hf.le hF.le) (mul_nonneg hg.le hG.le) hαβ)

end GI
