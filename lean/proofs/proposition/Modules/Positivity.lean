import CurvatureDecomposition

open scoped BigOperators

namespace GI

lemma hessian_pos (p x y : ℝ) (hp : 1<p) (hx : 0<x) (hy : 0<y) :
    0<gibiliscoIsola42Hessian p x y := by
  unfold gibiliscoIsola42Hessian
  split
  · exact mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos hx _)
  · rename_i hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.rpow_lt_rpow hx.le h (sub_pos.mpr hp)))
        (sub_neg.mpr h)
    · exact div_pos
        (sub_pos.mpr (Real.rpow_lt_rpow hy.le h (sub_pos.mpr hp)))
        (sub_pos.mpr h)

lemma sum_square_le_square_sum {ι : Type*} [Fintype ι] (f : ι→ℝ)
    (hf : ∀ i,0≤f i) :
    (∑ i,(f i)^2)≤(∑ i,f i)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (hf i)

lemma deleted_sum_le_square {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→ℝ)
    (hf : ∀ i,0≤f i) (a : ι) :
    (∑ i,(f i)^2)-(f a)^2 ≤ ((∑ i,f i)-f a)^2 := by
  let g := fun i => if i=a then 0 else f i
  have h₁ : ∑ i,g i = (∑ i,f i)-f a := by
    have hh : ∑ i, (g i+(if i=a then f a else 0)) = ∑ i,f i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i=a <;> simp [g,h]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at hh
    simp at hh
    linarith
  have h₂ : ∑ i,(g i)^2 = (∑ i,(f i)^2)-(f a)^2 := by
    have hh : ∑ i, ((g i)^2+(if i=a then (f a)^2 else 0)) = ∑ i,(f i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i=a <;> simp [g,h]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at hh
    simp at hh
    linarith
  rw [←h₁,←h₂]
  exact sum_square_le_square_sum g (fun i => by dsimp [g]; split <;> simp [hf])

theorem curvature_nonneg (p : ℝ) (s : Fin n → ℝ) (hn : 0<n) (hp : 1<p)
    (hs : ∀ i, 0<s i) : 0≤gibiliscoIsola42ScalarCurvature p s := by
  rw [curvature_decomposition p s hn hp hs]
  dsimp only
  let x : Fin n → ℝ := fun i => p * Real.rpow (s i) (1/p)
  let g : Fin n → ℝ := fun i => Real.rpow (x i) (p-1)
  let h : Fin n → Fin n → ℝ := fun i j => gibiliscoIsola42Hessian p (x i) (x j)
  let T : ℝ := ∑ i,∑ j,h i j
  let S : ℝ := ∑ i,∑ j,(h i j)^2
  have hh (i j : Fin n) : 0<h i j := hessian_pos p _ _ hp
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (hs i) _))
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (hs j) _))
  change 0≤(∑ i,(g i)^2*((T-h i i)^2-(S-(h i i)^2)))/(∑ i,(g i)^2)^2
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (sq_nonneg _)
  apply sub_nonneg.mpr
  have hdel := deleted_sum_le_square (fun a : Fin n×Fin n => h a.1 a.2)
    (fun a => (hh a.1 a.2).le) (i,i)
  simpa only [Fintype.sum_prod_type,T,S] using hdel

end GI
