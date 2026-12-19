import TangentMonotone

open Set

namespace GI

lemma weight_sum_strict_mixing (p a b c d : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hac : c<a) (hbc : b<c) (hs : a+b=c+d) :
    scaledWeight p a+scaledWeight p b < scaledWeight p c+scaledWeight p d := by
  have hp0 : 0<p := by linarith
  let r := 2*(p-1)/p
  have hr : 0<r := div_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) hp0
  have hr1 : r<1 := (div_lt_iff₀ hp0).2 (by linarith)
  let t := (a-c)/(a-b)
  have hn : 0<a-b := by linarith
  have ht : 0<t := div_pos (sub_pos.mpr hac) hn
  have ht1 : t<1 := (div_lt_one hn).2 (by linarith)
  have h1 : (1-t)*a+t*b=c := by
    dsimp [t]; field_simp [hn.ne']; ring
  have h2 : (1-t)*b+t*a=d := by
    dsimp [t]; field_simp [hn.ne']
    linarith only [congrArg (fun x : ℝ => x*(a-b)) hs]
  have hconc := Real.strictConcaveOn_rpow hr hr1
  have hA := hconc.2 ha.le hb.le (by linarith : a≠b) (sub_pos.mpr ht1) ht (sub_add_cancel _ _)
  have hB := hconc.2 hb.le ha.le (by linarith : b≠a) (sub_pos.mpr ht1) ht (sub_add_cancel _ _)
  change (1-t)*a^r+t*b^r < ((1-t)*a+t*b)^r at hA
  change (1-t)*b^r+t*a^r < ((1-t)*b+t*a)^r at hB
  rw [h1] at hA
  rw [h2] at hB
  have hsum : a^r+b^r<c^r+d^r := by linarith only [hA,hB]
  have hmult := mul_lt_mul_of_pos_left hsum (Real.rpow_pos_of_pos hp0 (2*(p-1)))
  simp only [scaledWeight_form p a hp0 ha,scaledWeight_form p b hp0 hb,
    scaledWeight_form p c hp0 hc,scaledWeight_form p d hp0 hd]
  dsimp [r] at hmult
  linarith only [hmult]

lemma pair_curvature_strict (p : ℝ) (s t : Fin 2→ℝ) (hp : 1<p) (hp' : p<2)
    (hs : gibiliscoIsola42Spectrum s) (ht : gibiliscoIsola42Spectrum t)
    (hmore : s 0<t 0) :
    gibiliscoIsola42ScalarCurvature p s < gibiliscoIsola42ScalarCurvature p t := by
  let a := t 0
  let b := t 1
  let c := s 0
  let d := s 1
  have ha : 0<a := ht.2.1 0
  have hb : 0<b := ht.2.1 1
  have hc : 0<c := hs.2.1 0
  have hd : 0<d := hs.2.1 1
  have hta : a+b=1 := by simpa [a,b,Fin.sum_univ_two] using ht.2.2
  have hsa : c+d=1 := by simpa [c,d,Fin.sum_univ_two] using hs.2.2
  have hsum : a+b=c+d := hta.trans hsa.symm
  have hab : b≤a := ht.1 (by decide : (0:Fin 2)≤1)
  have hcd : d≤c := hs.1 (by decide : (0:Fin 2)≤1)
  have hac : c<a := hmore
  have hbd : b<d := by linarith
  have hbc : b<c := hbd.trans_le hcd
  have hp0 : 0<p := by linarith
  let wa := scaledWeight p a+scaledWeight p b
  let wc := scaledWeight p c+scaledWeight p d
  have hwa : 0<wa := add_pos (scaledWeight_pos p a hp0 ha) (scaledWeight_pos p b hp0 hb)
  have hwc : 0<wc := add_pos (scaledWeight_pos p c hp0 hc) (scaledWeight_pos p d hp0 hd)
  have hw : wa<wc := weight_sum_strict_mixing p a b c d hp hp' ha hb hc hd hac hbc hsum
  have hz := scaled_hessian_pair_mixing p a b c d hp hp' ha hb hc hd hab hac.le hbc.le hsum
  have hdiag := tangent_diag_mixing p a b c d hp hp' ha hb hc hd hab hac.le hcd hbd.le hsum
  let za := scaledHessian p a b
  let zc := scaledHessian p c d
  let ta := tangentDiag p a b
  let tc := tangentDiag p c d
  have hza : 0<za := hessian_pos p _ _ hp (mul_pos hp0 (Real.rpow_pos_of_pos ha _))
    (mul_pos hp0 (Real.rpow_pos_of_pos hb _))
  have hzc : 0<zc := hessian_pos p _ _ hp (mul_pos hp0 (Real.rpow_pos_of_pos hc _))
    (mul_pos hp0 (Real.rpow_pos_of_pos hd _))
  have hta' : 0<ta := tangent_diag_pos p a b hp ha hb
  have htc' : 0<tc := tangent_diag_pos p c d hp hc hd
  have hz' : zc≤za := hz
  have ht' : tc≤ta := hdiag
  have hN : 2*zc^2+4*zc*tc ≤ 2*za^2+4*za*ta := by
    have h1 := mul_le_mul hz' hz' hzc.le hza.le
    have h2 := mul_le_mul hz' ht' htc'.le hza.le
    nlinarith only [h1,h2]
  have hNpos : 0<2*za^2+4*za*ta := by positivity
  rw [two_curvature p s hwc.ne',two_curvature p t hwa.ne']
  change (2*zc^2+4*zc*tc)/wc<(2*za^2+4*za*ta)/wa
  exact (div_le_div_of_nonneg_right hN hwc.le).trans_lt (div_lt_div_of_pos_left hNpos hwa hw)

theorem dimension_two (p : ℝ) (hp : 1<p) (hp' : p<2) (s t : Fin 2→ℝ)
    (hs : gibiliscoIsola42Spectrum s) (ht : gibiliscoIsola42Spectrum t)
    (hm : gibiliscoIsola42MoreMixed s t) :
    gibiliscoIsola42ScalarCurvature p s ≤ gibiliscoIsola42ScalarCurvature p t ∧
      (s≠t → gibiliscoIsola42ScalarCurvature p s < gibiliscoIsola42ScalarCurvature p t) := by
  have h := hm 1 (by decide) (by decide)
  simp only [Fin.sum_univ_two] at h
  norm_num at h
  by_cases he : s=t
  · subst t
    exact ⟨le_rfl,fun h => (h rfl).elim⟩
  · have hne : s 0≠t 0 := by
      intro h0
      apply he
      have hs' := hs.2.2
      have ht' := ht.2.2
      simp only [Fin.sum_univ_two] at hs' ht'
      have h1 : s 1=t 1 := by linarith
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have hh := pair_curvature_strict p s t hp hp' hs ht (lt_of_le_of_ne h hne)
    exact ⟨hh.le,fun _ => hh⟩

end GI
