import DeletedHessian

open Finset Set
open scoped BigOperators

namespace GI

variable {n : ℕ}

lemma hessian_ge_min_diag (p a b : ℝ) (hp : 1<p) (hp' : p<2) (ha : 0<a) (hb : 0<b) :
    min (scaledHessian p a a) (scaledHessian p b b) ≤ scaledHessian p a b := by
  wlog hab : a≤b generalizing a b
  · rw [min_comm,scaled_hessian_symm p a b]
    exact this b a hb ha (le_of_not_ge hab)
  have hp0 : 0<p := by linarith
  let A := p*a^(1/p)
  let B := p*b^(1/p)
  have hA : 0<A := mul_pos hp0 (Real.rpow_pos_of_pos ha _)
  have hB : 0<B := mul_pos hp0 (Real.rpow_pos_of_pos hb _)
  have hAB : A≤B := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab (by positivity)) hp0.le
  rw [min_eq_right (scaled_diag_antitone p a b hp hp' ha hab)]
  change gibiliscoIsola42Hessian p B B ≤ gibiliscoIsola42Hessian p A B
  rw [hessian_integral p B B hp hB hB,hessian_integral p A B hp hA hB]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp.le)
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply ContinuousOn.rpow_const
    · fun_prop
    · intro u _
      left
      rw [show u*B+(1-u)*B=B by ring]
      exact hB.ne'
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply ContinuousOn.rpow_const
    · fun_prop
    · intro u hu
      exact Or.inl ((scaled_argument_pos p a b u hp0 ha hb hu).ne')
  · intro u hu
    rw [show u*B+(1-u)*B=B by ring]
    exact Real.rpow_le_rpow_of_nonpos (scaled_argument_pos p a b u hp0 ha hb hu)
      (by linarith only [mul_le_mul_of_nonneg_left hAB hu.1]) (by linarith)

lemma sum_split_diag (h : Fin n × Fin n → ℝ) :
    (∑ a, h a) = (∑ i : Fin n,h (i,i)) + ∑ i : Fin n, ∑ j ∈ univ.erase i, h (i,j) := by
  rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (add_sum_erase univ (fun j => h (i,j)) (mem_univ i)).symm

lemma total_mass_bound (h : Fin n × Fin n → ℝ) (hh : ∀ a, 0≤h a)
    (hmin : ∀ i j, min (h (i,i)) (h (j,j)) ≤ h (i,j)) :
    let H := ∑ a,h a
    let F := H^2-∑ a,(h a)^2
    (∑ i : Fin n, 2*h (i,i)*(H-h (i,i))) ≤ 4*F/3 := by
  dsimp only
  let d := fun i : Fin n => h (i,i)
  let D := ∑ i,d i
  let O := ∑ i : Fin n,∑ j ∈ univ.erase i,h (i,j)
  let SD := ∑ i,(d i)^2
  let SO := ∑ i : Fin n,∑ j ∈ univ.erase i,(h (i,j))^2
  have hH : ∑ a,h a = D+O := sum_split_diag h
  have hS : ∑ a,(h a)^2 = SD+SO := sum_split_diag _
  have hD : 0≤D := sum_nonneg (fun _ _ => hh _)
  have hO : 0≤O := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hh _))
  have hSD : SD≤D^2 := sum_square_le_square_sum d (fun _ => hh _)
  have hSO : SO≤O^2 := by
    let g : Fin n × Fin n → ℝ := fun a => if a.1=a.2 then 0 else h a
    have hg (a) : 0≤g a := by simp only [g]; split <;> simp [hh]
    have hgD : ∑ i : Fin n,g (i,i)=0 := by simp [g]
    have hgO : (∑ i : Fin n,∑ j ∈ univ.erase i,g (i,j))=O := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      exact ite_eq_right (Ne.symm (mem_erase.mp hj).1)
    have hgSD : ∑ i : Fin n,(g (i,i))^2=0 := by simp [g]
    have hgSO : (∑ i : Fin n,∑ j ∈ univ.erase i,(g (i,j))^2)=SO := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      simp [g,Ne.symm (mem_erase.mp hj).1]
    have hsq := sum_square_le_square_sum g hg
    rw [sum_split_diag g,sum_split_diag (fun a => (g a)^2),hgD,hgO,hgSD,hgSO,zero_add,zero_add] at hsq
    exact hsq
  have hDO : D^2-SD ≤ D*O := by
    rw [←offDiagonalMass_formula univ d]
    unfold O
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hi : d i≤D := single_le_sum (fun k _ => hh (k,k)) (mem_univ i)
    have hj' : d j≤D := single_le_sum (fun k _ => hh (k,k)) (mem_univ j)
    rcases le_total (d i) (d j) with hij|hji
    · have hle := hmin i j
      change min (d i) (d j)≤h (i,j) at hle
      rw [min_eq_left hij] at hle
      simpa only [mul_comm (d j) (d i)] using mul_le_mul hj' hle (hh _) hD
    · have hle := hmin i j
      change min (d i) (d j)≤h (i,j) at hle
      rw [min_eq_right hji] at hle
      exact mul_le_mul hi hle (hh _) hD
  rw [hH,hS]
  have he : (∑ i : Fin n,2*h (i,i)*(D+O-h (i,i)))=2*D*(D+O)-2*SD := by
    change (∑ i,2*d i*(D+O-d i))=_
    calc
      _ = ∑ i,(2*(D+O)*d i-2*(d i)^2) := by apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [sum_sub_distrib,←mul_sum,←mul_sum]; ring
  rw [he]
  nlinarith only [hDO,hSO,hSD]

end GI
