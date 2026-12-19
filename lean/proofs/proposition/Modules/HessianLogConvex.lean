import LogConvexIntegral

open Set MeasureTheory intervalIntegral

namespace GI

noncomputable def hessianIntegrand (p a b u : ℝ) : ℝ :=
  (p-1)*(u*(p*a^(1/p))+(1-u)*(p*b^(1/p)))^(p-2)

lemma hessianIntegrand_nonneg (p a b u : ℝ) (hp : 1<p) (ha : 0<a) (hb : 0<b)
    (hu : u∈Icc 0 1) : 0≤hessianIntegrand p a b u := by
  unfold hessianIntegrand
  exact mul_nonneg (sub_nonneg.mpr hp.le)
    (Real.rpow_nonneg (scaled_argument_pos p a b u (by linarith) ha hb hu).le _)

lemma hessianIntegrand_continuous (p a b : ℝ) (hp : 1<p) (ha : 0<a) (hb : 0<b) :
    ContinuousOn (hessianIntegrand p a b) (Icc 0 1) := by
  unfold hessianIntegrand
  apply ContinuousOn.const_mul
  apply ContinuousOn.rpow_const
  · fun_prop
  · exact fun u hu => Or.inl (scaled_argument_pos p a b u (by linarith) ha hb hu).ne'

lemma hessianIntegrand_integral (p a b : ℝ) (hp : 1<p) (ha : 0<a) (hb : 0<b) :
    (∫ u in (0:ℝ)..1, hessianIntegrand p a b u) = scaledHessian p a b := by
  unfold hessianIntegrand scaledHessian
  rw [intervalIntegral.integral_const_mul]
  exact (hessian_integral p _ _ hp (mul_pos (by linarith) (Real.rpow_pos_of_pos ha _))
    (mul_pos (by linarith) (Real.rpow_pos_of_pos hb _))).symm

lemma positive_mix (a b α β : ℝ) (ha : 0<a) (hb : 0<b) (hα : 0≤α) (hβ : 0≤β)
    (hαβ : α+β=1) : 0<α*a+β*b := by
  rcases eq_or_lt_of_le hα with hz|hp
  · have hβ1 : β=1 := by linarith
    simp [←hz,hβ1,hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos hp ha) (mul_nonneg hβ hb.le)

theorem hessianIntegrand_logconvex (p a b c d α β u : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hα : 0≤α) (hβ : 0≤β) (hαβ : α+β=1) (hu : u∈Icc 0 1) :
    hessianIntegrand p (α*a+β*c) (α*b+β*d) u ≤
      (hessianIntegrand p a b u)^α*(hessianIntegrand p c d u)^β := by
  have hp0 : 0<p := by linarith
  have hr0 : 0≤1/p := by positivity
  have hr1 : 1/p≤1 := (div_le_iff₀ hp0).2 (by linarith)
  let z := u*(p*a^(1/p))+(1-u)*(p*b^(1/p))
  let w := u*(p*c^(1/p))+(1-u)*(p*d^(1/p))
  let v := u*(p*(α*a+β*c)^(1/p))+(1-u)*(p*(α*b+β*d)^(1/p))
  have hz : 0<z := scaled_argument_pos p a b u hp0 ha hb hu
  have hw : 0<w := scaled_argument_pos p c d u hp0 hc hd hu
  have hv : 0<v := scaled_argument_pos p _ _ u hp0
    (positive_mix a c α β ha hc hα hβ hαβ) (positive_mix b d α β hb hd hα hβ hαβ) hu
  have hA := rpow_mix_concave (1/p) a c α β hr0 hr1 ha.le hc.le hα hβ hαβ
  have hB := rpow_mix_concave (1/p) b d α β hr0 hr1 hb.le hd.le hα hβ hαβ
  have hbound : α*z+β*w ≤ v := by
    dsimp [z,w,v]
    have hx := mul_le_mul_of_nonneg_left hA (mul_nonneg hu.1 hp0.le)
    have hy := mul_le_mul_of_nonneg_left hB (mul_nonneg (sub_nonneg.mpr hu.2) hp0.le)
    linarith only [hx,hy]
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα hβ hz.le hw.le hαβ
  have hh : v^(p-2) ≤ (z^α*w^β)^(p-2) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hw _))
      (hgm.trans hbound) (by linarith)
  rw [Real.mul_rpow (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hw.le _),
    ←Real.rpow_mul hz.le,←Real.rpow_mul hw.le,mul_comm α (p-2),mul_comm β (p-2),
    Real.rpow_mul hz.le,Real.rpow_mul hw.le] at hh
  change (p-1)*v^(p-2) ≤ ((p-1)*z^(p-2))^α*((p-1)*w^(p-2))^β
  rw [Real.mul_rpow (sub_nonneg.mpr hp.le) (Real.rpow_nonneg hz.le _),
    Real.mul_rpow (sub_nonneg.mpr hp.le) (Real.rpow_nonneg hw.le _)]
  have he : (p-1)^α*(z^(p-2))^α*((p-1)^β*(w^(p-2))^β) =
      (p-1)*((z^(p-2))^α*(w^(p-2))^β) := by
    rw [show (p-1)^α*(z^(p-2))^α*((p-1)^β*(w^(p-2))^β) =
      ((p-1)^α*(p-1)^β)*((z^(p-2))^α*(w^(p-2))^β) by ring,
      ←Real.rpow_add (sub_pos.mpr hp),hαβ,Real.rpow_one]
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp.le)

theorem scaled_hessian_logconvex (p a b c d α β : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hα : 0≤α) (hβ : 0≤β) (hαβ : α+β=1) :
    scaledHessian p (α*a+β*c) (α*b+β*d) ≤
      (scaledHessian p a b)^α*(scaledHessian p c d)^β := by
  have hAc := positive_mix a c α β ha hc hα hβ hαβ
  have hBd := positive_mix b d α β hb hd hα hβ hαβ
  have hfi (a b : ℝ) (ha : 0<a) (hb : 0<b) :
      IntervalIntegrable (hessianIntegrand p a b) volume 0 1 :=
    (hessianIntegrand_continuous p a b hp ha hb).intervalIntegrable_of_Icc zero_le_one
  have hp0 : 0<p := by linarith
  have hF (a b : ℝ) (ha : 0<a) (hb : 0<b) :
      0<∫ u in (0:ℝ)..1, hessianIntegrand p a b u := by
    rw [hessianIntegrand_integral p a b hp ha hb]
    exact hessian_pos p _ _ hp (mul_pos hp0 (Real.rpow_pos_of_pos ha _))
      (mul_pos hp0 (Real.rpow_pos_of_pos hb _))
  have h := integrated_geometric_bound (hessianIntegrand p a b) (hessianIntegrand p c d)
    (hessianIntegrand p (α*a+β*c) (α*b+β*d)) α β hα hβ hαβ
    (hfi a b ha hb) (hfi c d hc hd) (hfi _ _ hAc hBd)
    (fun u hu => hessianIntegrand_nonneg p a b u hp ha hb hu)
    (fun u hu => hessianIntegrand_nonneg p c d u hp hc hd hu)
    (hF a b ha hb) (hF c d hc hd)
    (fun u hu => hessianIntegrand_logconvex p a b c d α β u hp hp' ha hb hc hd hα hβ hαβ hu)
  rwa [hessianIntegrand_integral p _ _ hp hAc hBd,hessianIntegrand_integral p _ _ hp ha hb,
    hessianIntegrand_integral p _ _ hp hc hd] at h

end GI
