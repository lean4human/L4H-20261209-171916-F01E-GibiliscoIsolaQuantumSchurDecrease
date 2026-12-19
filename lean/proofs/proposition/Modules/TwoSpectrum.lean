import HessianConvex

open scoped BigOperators

namespace GI

noncomputable def scaledWeight (p a : ℝ) : ℝ :=
  ((p*a^(1/p))^(p-1))^2

lemma scaled_hessian_symm (p a b : ℝ) :
    scaledHessian p a b = scaledHessian p b a := by
  have h (x y : ℝ) : gibiliscoIsola42Hessian p x y =
      gibiliscoIsola42Hessian p y x := by
    by_cases he : x=y
    · subst y
      rfl
    · simp only [gibiliscoIsola42Hessian,ite_eq_right he,ite_eq_right (Ne.symm he)]
      field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (Ne.symm he)]
      ring
  exact h _ _

lemma scaled_hessian_pair_mixing (p a b c d : ℝ) (hp : 1<p) (hp' : p<2)
    (ha : 0<a) (hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (hab : b≤a) (hac : c≤a) (hbc : b≤c) (hs : a+b=c+d) :
    scaledHessian p c d ≤ scaledHessian p a b := by
  by_cases h : a=b
  · have h' : c=a := by linarith
    have h'' : d=b := by linarith
    simp [h',h'']
  · let t := (a-c)/(a-b)
    have hden : 0<a-b := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm h))
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hac) hden.le
    have ht' : t≤1 := (div_le_one hden).2 (by linarith)
    have h1 : (1-t)*a+t*b=c := by
      dsimp [t]
      field_simp [hden.ne']
      ring
    have h2 : (1-t)*b+t*a=d := by
      dsimp [t]
      field_simp [hden.ne']
      linarith only [congrArg (fun x : ℝ => x*(a-b)) hs]
    have hh := scaled_hessian_convex p a b b a (1-t) t hp hp' ha hb hb ha
      (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
    rw [h1,h2,scaled_hessian_symm p b a] at hh
    linarith only [hh]

lemma scaledWeight_form (p a : ℝ) (hp : 0<p) (ha : 0<a) :
    scaledWeight p a = p^(2*(p-1)) * a^(2*(p-1)/p) := by
  unfold scaledWeight
  rw [←Real.rpow_natCast ((p*a^(1/p))^(p-1)) 2,
      ←Real.rpow_mul (mul_nonneg hp.le (Real.rpow_nonneg ha.le _))]
  norm_num
  rw [Real.mul_rpow hp.le (Real.rpow_nonneg ha.le _),←Real.rpow_mul ha.le]
  congr 2 <;> ring

lemma two_curvature (p : ℝ) (s : Fin 2 → ℝ)
    (hW : scaledWeight p (s 0)+scaledWeight p (s 1)≠0) :
    let a := s 0
    let b := s 1
    let z := scaledHessian p a b
    let h := scaledHessian p a a
    let k := scaledHessian p b b
    let w := scaledWeight p a
    let v := scaledWeight p b
    gibiliscoIsola42ScalarCurvature p s =
      (2*z^2+4*z*((v*h+w*k)/(w+v)))/(w+v) := by
  dsimp only
  unfold gibiliscoIsola42ScalarCurvature
  dsimp only
  simp only [Fin.sum_univ_two]
  let a := s 0
  let b := s 1
  let w := scaledWeight p a
  let v := scaledWeight p b
  let h := scaledHessian p a a
  let k := scaledHessian p b b
  let z := scaledHessian p a b
  have hsym : scaledHessian p b a = z := scaled_hessian_symm p b a
  have hh : w+v≠0 := hW
  change (((h+z+(scaledHessian p b a+k)-(w*h+v*k)/(w+v))^2) -
    (h^2+z^2+((scaledHessian p b a)^2+k^2)-2*((w*h^2+v*k^2)/(w+v))+
      ((w*h+v*k)/(w+v))^2))/(w+v) =
    (2*z^2+4*z*((v*h+w*k)/(w+v)))/(w+v)
  rw [hsym]
  field_simp [hh]
  ring

end GI
