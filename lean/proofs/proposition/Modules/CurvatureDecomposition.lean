import Target

open scoped BigOperators

namespace GI

variable {n : ℕ}

lemma curvature_algebra (w d : Fin n → ℝ) (T S : ℝ)
    (hW : (∑ i, w i) ≠ 0) :
    (((T-(∑ i,w i*d i)/(∑ i,w i))^2) -
      (S-2*((∑ i,w i*(d i)^2)/(∑ i,w i))+
        ((∑ i,w i*d i)/(∑ i,w i))^2))/(∑ i,w i) =
    (∑ i,w i*((T-d i)^2-(S-(d i)^2)))/(∑ i,w i)^2 := by
  have he (i : Fin n) : w i*((T-d i)^2-(S-(d i)^2)) =
      (T^2-S)*w i-(2*T)*(w i*d i)+2*(w i*(d i)^2) := by ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  field_simp [hW]
  ring

theorem curvature_decomposition (p : ℝ) (s : Fin n → ℝ)
    (hn : 0<n) (hp : 1<p) (hs : ∀ i, 0<s i) :
    let x : Fin n → ℝ := fun i => p * Real.rpow (s i) (1/p)
    let g : Fin n → ℝ := fun i => Real.rpow (x i) (p-1)
    let h : Fin n → Fin n → ℝ := fun i j => gibiliscoIsola42Hessian p (x i) (x j)
    let W := ∑ i, (g i)^2
    let T := ∑ i, ∑ j, h i j
    let S := ∑ i, ∑ j, (h i j)^2
    gibiliscoIsola42ScalarCurvature p s =
      (∑ i,(g i)^2*((T-h i i)^2-(S-(h i i)^2)))/W^2 := by
  dsimp only
  let x : Fin n → ℝ := fun i => p * Real.rpow (s i) (1/p)
  let g : Fin n → ℝ := fun i => Real.rpow (x i) (p-1)
  let h : Fin n → Fin n → ℝ := fun i j => gibiliscoIsola42Hessian p (x i) (x j)
  have hg (i : Fin n) : 0<g i := Real.rpow_pos_of_pos
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (hs i) _)) _
  have hW : (∑ i : Fin n,(g i)^2)≠0 := by
    apply ne_of_gt
    have i : Fin n := ⟨0,hn⟩
    exact lt_of_lt_of_le (sq_pos_of_pos (hg i))
      (Finset.single_le_sum (fun j _ => sq_nonneg (g j)) (Finset.mem_univ i))
  unfold gibiliscoIsola42ScalarCurvature
  dsimp only
  exact curvature_algebra (fun i => (g i)^2) (fun i => h i i)
    (∑ i,∑ j,h i j) (∑ i,∑ j,(h i j)^2) hW

end GI
