import TwoSpectrum

open Set

namespace GI

lemma scaledWeight_pos (p a : ℝ) (hp : 0<p) (ha : 0<a) : 0<scaledWeight p a := by
  unfold scaledWeight
  exact sq_pos_of_pos (Real.rpow_pos_of_pos (mul_pos hp (Real.rpow_pos_of_pos ha _)) _)

lemma scaledWeight_mono (p a b : ℝ) (hp : 1<p) (ha : 0<a) (hb : a≤b) :
    scaledWeight p a ≤ scaledWeight p b := by
  have hp0 : 0<p := by linarith
  rw [scaledWeight_form p a hp0 ha,scaledWeight_form p b hp0 (lt_of_lt_of_le ha hb)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hb (by positivity)) (Real.rpow_nonneg hp0.le _)

lemma scaled_diag_antitone (p a b : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hab : a≤b) :
    scaledHessian p b b ≤ scaledHessian p a a := by
  have hp0 : 0<p := by linarith
  have hbase : p*a^(1/p)≤p*b^(1/p) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab (by positivity)) hp0.le
  unfold scaledHessian gibiliscoIsola42Hessian
  simp only [ite_eq_left rfl]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (mul_pos hp0 (Real.rpow_pos_of_pos ha _)) hbase (by linarith)) (sub_nonneg.mpr hp.le)

lemma scaled_diag_sum_mixing (p a b c d : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (hab : b≤a) (hac : c≤a) (hbc : b≤c) (hs : a+b=c+d) :
    scaledHessian p c c + scaledHessian p d d ≤ scaledHessian p a a+scaledHessian p b b := by
  by_cases h : a=b
  · have h' : c=a := by linarith
    have h'' : d=b := by linarith
    simp [h',h'']
  · let t := (a-c)/(a-b)
    have hden : 0<a-b := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm h))
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hac) hden.le
    have ht' : t≤1 := (div_le_one hden).2 (by linarith)
    have h1 : (1-t)*a+t*b=c := by
      dsimp [t]; field_simp [hden.ne']; ring
    have h2 : (1-t)*b+t*a=d := by
      dsimp [t]; field_simp [hden.ne']
      linarith only [congrArg (fun x : ℝ => x*(a-b)) hs]
    have hl := scaled_hessian_convex p a a b b (1-t) t hp hp' ha ha hb hb
      (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
    have hr := scaled_hessian_convex p b b a a (1-t) t hp hp' hb hb ha ha
      (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
    rw [h1] at hl
    rw [h2] at hr
    linarith only [hl,hr]

lemma pair_weight_ratio (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hac : c≤a) (hbd : b≤d) :
    c/(c+d)≤a/(a+b) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  have h := mul_le_mul hac hbd hb.le ha.le
  nlinarith

end GI
