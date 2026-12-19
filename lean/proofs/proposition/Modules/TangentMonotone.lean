import WeightMonotone

namespace GI

noncomputable def tangentDiag (p a b : ℝ) : ℝ :=
  (scaledWeight p b*scaledHessian p a a + scaledWeight p a*scaledHessian p b b)/
    (scaledWeight p a+scaledWeight p b)

lemma tangent_diag_pos (p a b : ℝ) (hp : 1<p) (ha : 0<a) (hb : 0<b) :
    0<tangentDiag p a b := by
  have hp0 : 0<p := by linarith
  have hw := scaledWeight_pos p a hp0 ha
  have hv := scaledWeight_pos p b hp0 hb
  have hA := hessian_pos p (p*a^(1/p)) (p*a^(1/p)) hp
    (mul_pos hp0 (Real.rpow_pos_of_pos ha _)) (mul_pos hp0 (Real.rpow_pos_of_pos ha _))
  have hB := hessian_pos p (p*b^(1/p)) (p*b^(1/p)) hp
    (mul_pos hp0 (Real.rpow_pos_of_pos hb _)) (mul_pos hp0 (Real.rpow_pos_of_pos hb _))
  exact div_pos (add_pos (mul_pos hv hA) (mul_pos hw hB)) (add_pos hw hv)

lemma tangent_diag_mixing (p a b c d : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hab : b≤a) (hac : c≤a) (hcd : d≤c) (hbd : b≤d)
    (hs : a+b=c+d) :
    tangentDiag p c d ≤ tangentDiag p a b := by
  have hp0 : 0<p := by linarith
  let wa := scaledWeight p a
  let wb := scaledWeight p b
  let wc := scaledWeight p c
  let wd := scaledWeight p d
  let ha' := scaledHessian p a a
  let hb' := scaledHessian p b b
  let hc' := scaledHessian p c c
  let hd' := scaledHessian p d d
  let r := wa/(wa+wb)
  let s := wc/(wc+wd)
  have hwa : 0<wa := scaledWeight_pos p a hp0 ha
  have hwb : 0<wb := scaledWeight_pos p b hp0 hb
  have hwc : 0<wc := scaledWeight_pos p c hp0 hc
  have hwd : 0<wd := scaledWeight_pos p d hp0 hd
  have hratio : s≤r := pair_weight_ratio wa wb wc wd hwa hwb hwc hwd
    (scaledWeight_mono p c a hp hc hac) (scaledWeight_mono p b d hp hb hbd)
  have hs0 : 0 ≤ s := div_nonneg hwc.le (add_pos hwc hwd).le
  have hs1 : s≤1 := (div_le_one (add_pos hwc hwd)).2 (by linarith)
  have hsHalf : 1/2 ≤ s := by
    apply (le_div_iff₀ (add_pos hwc hwd)).2
    have h := scaledWeight_mono p d c hp hd hcd
    change wd≤wc at h
    linarith
  have hhigh : hd'≤hb' := scaled_diag_antitone p b d hp hp' hb hbd
  have hsum : hc'+hd'≤ha'+hb' :=
    scaled_diag_sum_mixing p a b c d hp hp' ha hb hab hac (hbd.trans hcd) hs
  have horder : ha'≤hb' := scaled_diag_antitone p b a hp hp' hb hab
  have hfirst : (1-s)*hc'+s*hd'≤(1-s)*ha'+s*hb' := by
    have h1 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs1)
    have h2 := mul_le_mul_of_nonneg_left hhigh (by linarith : 0≤2*s-1)
    nlinarith only [h1,h2]
  have hsecond : (1-s)*ha'+s*hb'≤(1-r)*ha'+r*hb' := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr horder)]
  have hA : tangentDiag p a b=(1-r)*ha'+r*hb' := by
    change (wb*ha'+wa*hb')/(wa+wb)=(1-wa/(wa+wb))*ha'+wa/(wa+wb)*hb'
    field_simp [(add_pos hwa hwb).ne']
    ring
  have hB : tangentDiag p c d=(1-s)*hc'+s*hd' := by
    change (wd*hc'+wc*hd')/(wc+wd)=(1-wc/(wc+wd))*hc'+wc/(wc+wd)*hd'
    field_simp [(add_pos hwc hwd).ne']
    ring
  rw [hA,hB]
  exact hfirst.trans hsecond

end GI
