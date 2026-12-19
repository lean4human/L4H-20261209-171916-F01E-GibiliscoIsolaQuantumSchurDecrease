import PowerConvexity

open Set MeasureTheory intervalIntegral

namespace GI

noncomputable def scaledHessian (p a b : ℝ) : ℝ :=
  gibiliscoIsola42Hessian p (p*a^(1/p)) (p*b^(1/p))

lemma scaled_argument_pos (p a b u : ℝ) (hp : 0<p) (ha : 0<a) (hb : 0<b)
    (hu : u∈Icc (0:ℝ) 1) :
    0<u*(p*a^(1/p))+(1-u)*(p*b^(1/p)) := by
  by_cases h : u=0
  · simpa [h] using mul_pos hp (Real.rpow_pos_of_pos hb (1/p))
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm h))
      (mul_pos hp (Real.rpow_pos_of_pos ha _))) (mul_nonneg (sub_nonneg.mpr hu.2)
      (mul_nonneg hp.le (Real.rpow_nonneg hb.le _)))

lemma rpow_mix_concave (r a b α β : ℝ) (hr : 0≤r) (hr' : r≤1)
    (ha : 0≤a) (hb : 0≤b) (hα : 0≤α) (hβ : 0≤β) (h : α+β=1) :
    α*a^r+β*b^r ≤ (α*a+β*b)^r := by
  exact (Real.concaveOn_rpow hr hr').2 ha hb hα hβ h

theorem scaled_hessian_convex (p a b c d α β : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hα : 0≤α) (hβ : 0≤β) (hαβ : α+β=1) :
    scaledHessian p (α*a+β*c) (α*b+β*d) ≤
      α*scaledHessian p a b+β*scaledHessian p c d := by
  have hp0 : 0<p := by linarith
  have hr0 : 0≤1/p := by positivity
  have hr1 : 1/p≤1 := by
    apply (div_le_iff₀ hp0).2
    linarith
  have hm (a c : ℝ) (ha : 0<a) (hc : 0<c) : 0<α*a+β*c := by
    rcases eq_or_lt_of_le hα with hzero|hpos
    · have hβ1 : β=1 := by linarith
      simp [←hzero,hβ1,hc]
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos ha) (mul_nonneg hβ hc.le)
  have hAc := hm a c ha hc
  have hBd := hm b d hb hd
  let F (a b u : ℝ) := (u*(p*a^(1/p))+(1-u)*(p*b^(1/p)))^(p-2)
  have hcont (a b : ℝ) (ha : 0<a) (hb : 0<b) : ContinuousOn (F a b) (Icc 0 1) := by
    unfold F
    apply ContinuousOn.rpow_const
    · fun_prop
    · exact fun u hu => Or.inl ((scaled_argument_pos p a b u hp0 ha hb hu).ne')
  have hlocal (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      F (α*a+β*c) (α*b+β*d) u ≤ α*F a b u+β*F c d u := by
    let z := u*(p*a^(1/p))+(1-u)*(p*b^(1/p))
    let w := u*(p*c^(1/p))+(1-u)*(p*d^(1/p))
    let v := u*(p*(α*a+β*c)^(1/p))+(1-u)*(p*(α*b+β*d)^(1/p))
    have hz : 0<z := scaled_argument_pos p a b u hp0 ha hb hu
    have hw : 0<w := scaled_argument_pos p c d u hp0 hc hd hu
    have hv : 0<v := scaled_argument_pos p _ _ u hp0 hAc hBd hu
    have hzw : 0<α*z+β*w := hm z w hz hw
    have hA := rpow_mix_concave (1/p) a c α β hr0 hr1 ha.le hc.le hα hβ hαβ
    have hB := rpow_mix_concave (1/p) b d α β hr0 hr1 hb.le hd.le hα hβ hαβ
    have hbound : α*z+β*w ≤ v := by
      dsimp [z,w,v]
      have hx := mul_le_mul_of_nonneg_left hA (mul_nonneg hu.1 hp0.le)
      have hy := mul_le_mul_of_nonneg_left hB (mul_nonneg (sub_nonneg.mpr hu.2) hp0.le)
      linarith only [hx,hy]
    change v^(p-2) ≤ α*z^(p-2)+β*w^(p-2)
    exact (Real.rpow_le_rpow_of_nonpos hzw hbound (by linarith)).trans
      ((convex_negative_power (p-2) (by linarith)).2 hz hw hα hβ hαβ)
  have hI (a b : ℝ) (ha : 0<a) (hb : 0<b) :
      scaledHessian p a b = (p-1)*(∫ u in (0:ℝ)..1,F a b u) := by
    exact hessian_integral p _ _ hp (mul_pos hp0 (Real.rpow_pos_of_pos ha _))
      (mul_pos hp0 (Real.rpow_pos_of_pos hb _))
  rw [hI _ _ hAc hBd,hI _ _ ha hb,hI _ _ hc hd]
  have hi : (∫ u in (0:ℝ)..1,F (α*a+β*c) (α*b+β*d) u) ≤
      ∫ u in (0:ℝ)..1, α*F a b u+β*F c d u := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (hcont _ _ hAc hBd).intervalIntegrable_of_Icc zero_le_one
    · exact (((hcont a b ha hb).const_mul α).add ((hcont c d hc hd).const_mul β)).intervalIntegrable_of_Icc zero_le_one
    · exact hlocal
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  · have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp.le)
    linarith only [hh]
  · exact ((hcont a b ha hb).const_mul α).intervalIntegrable_of_Icc zero_le_one
  · exact ((hcont c d hc hd).const_mul β).intervalIntegrable_of_Icc zero_le_one

end GI
