import MassBound

open Finset Set
open scoped BigOperators

namespace GI

variable {n : ℕ}

noncomputable def weightTotal (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, scaledWeight p (x i)

noncomputable def massTotal (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, scaledWeight p (x i) * deletedMass p x i

lemma weightTotal_pos (p : ℝ) (x : Fin n → ℝ) (hp : 0<p) (hx : ∀ i, 0<x i) (hn : 0<n) :
    0<weightTotal p x := by
  let i : Fin n := ⟨0,hn⟩
  exact (scaledWeight_pos p (x i) hp (hx i)).trans_le
    (single_le_sum (fun j _ => (scaledWeight_pos p (x j) hp (hx j)).le) (mem_univ i))

lemma massTotal_pos (p : ℝ) (x : Fin n → ℝ) (hp : 1<p) (hx : ∀ i, 0<x i) (hn : 2≤n) :
    0 < massTotal p x := by
  let i : Fin n := ⟨0,by omega⟩
  have h (j : Fin n) : 0<scaledWeight p (x j)*deletedMass p x j :=
    mul_pos (scaledWeight_pos p (x j) (by linarith) (hx j)) (deletedMass_pos p x hp hx hn j)
  exact (h i).trans_le (single_le_sum (fun j _ => (h j).le) (mem_univ i))

lemma mass_antitone (p : ℝ) (x : Fin n → ℝ) (hp : 1<p) (hp' : p<2)
    (hx : ∀ i,0<x i) (hs : Antitone x) : Antitone (deletedMass p x) := by
  intro i j hij
  by_cases he : i=j
  · rw [he]
  let h := spectrumHessian p x
  let H := ∑ a,h a
  have hpH (a : Fin n × Fin n) : 0≤h a := (scaledHessian_pos p _ _ hp (hx _) (hx _)).le
  have hd : h (i,i)≤h (j,j) := scaled_diag_antitone p (x j) (x i) hp hp' (hx j) (hs hij)
  have hinj : (i,i) ≠ (j,j) := fun heq => he (congrArg Prod.fst heq)
  have htwo : h (i,i)+h (j,j)≤H := by
    have hj : (j,j)∈(univ : Finset (Fin n × Fin n)).erase (i,i) :=
      mem_erase.mpr ⟨hinj.symm,mem_univ _⟩
    have hl := single_le_sum (fun a _ => hpH a) hj
    rw [sum_erase_eq_sub (mem_univ (i,i))] at hl
    change _ ≤ H-h (i,i) at hl
    linarith
  rw [deletedMass_formula,deletedMass_formula]
  change (H-h (j,j))^2-((∑ a,(h a)^2)-(h (j,j))^2) ≤
         (H-h (i,i))^2-((∑ a,(h a)^2)-(h (i,i))^2)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0≤H-h (i,i)-h (j,j) by linarith)]

lemma uniform_mass_bound (p : ℝ) (x : Fin n → ℝ) (hp : 1<p) (hp' : p<2)
    (hx : ∀ i,0<x i) (hs : Antitone x) (hn : 3≤n) (i : Fin n) :
    deletedMass p x i ≤ 2*massTotal p x/weightTotal p x := by
  let h := spectrumHessian p x
  let H := ∑ a,h a
  let F := H^2-∑ a,(h a)^2
  have hh (a : Fin n × Fin n) : 0≤h a := (scaledHessian_pos p _ _ hp (hx _) (hx _)).le
  have hsingle (j : Fin n) : h (j,j)≤H := single_le_sum (fun a _ => hh a) (mem_univ _)
  have hform (j : Fin n) : deletedMass p x j=F-2*h (j,j)*(H-h (j,j)) := by
    rw [deletedMass_formula]
    change (H-h (j,j))^2-((∑ a,(h a)^2)-(h (j,j))^2)=_
    unfold F
    ring
  have hle (j : Fin n) : deletedMass p x j≤F := by
    rw [hform]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hh _)) (sub_nonneg.mpr (hsingle j)))
  have hF : 0≤F := (deletedMass_pos p x hp hx (by omega) i).le.trans (hle i)
  have hsum := total_mass_bound h hh (fun i j => hessian_ge_min_diag p (x i) (x j) hp hp' (hx _) (hx _))
  change (∑ j : Fin n,2*h (j,j)*(H-h (j,j))) ≤ 4*F/3 at hsum
  have hsumF : (∑ j,deletedMass p x j) = (n:ℝ)*F-∑ j : Fin n,2*h (j,j)*(H-h (j,j)) := by
    simp_rw [hform,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hcount : (n:ℝ)/2≤n-4/3 := by
    have : (3:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hhalf : (n:ℝ)*F/2≤∑ j,deletedMass p x j := by
    rw [hsumF]
    have hmul := mul_le_mul_of_nonneg_right hcount hF
    linarith
  have hwanti : Antitone (fun j => scaledWeight p (x j)) := by
    intro a b hab
    exact scaledWeight_mono p _ _ hp (hx b) (hs hab)
  have hcheb := (hwanti.monovary (mass_antitone p x hp hp' hx hs)).sum_mul_sum_le_card_mul_sum
  have hW := weightTotal_pos p x (by linarith) hx (by omega)
  have hprod := mul_le_mul_of_nonneg_left hhalf hW.le
  change weightTotal p x * (∑ j,deletedMass p x j) ≤ (Fintype.card (Fin n):ℝ) * massTotal p x at hcheb
  simp only [Fintype.card_fin] at hcheb
  have hcancel : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hfW : F*weightTotal p x ≤ 2*massTotal p x := by
    apply (mul_le_mul_iff_right₀ hcancel).mp
    nlinarith only [hprod,hcheb]
  exact (hle i).trans ((le_div_iff₀ hW).mpr hfW)

lemma curvature_mass (p : ℝ) (x : Fin n → ℝ) (hp : 1<p) (hx : ∀ i,0<x i) (hn : 0<n) :
    gibiliscoIsola42ScalarCurvature p x = massTotal p x/(weightTotal p x)^2 := by
  rw [curvature_decomposition p x hn hp hx]
  unfold massTotal weightTotal
  congr 1
  apply sum_congr rfl
  intro i _
  rw [deletedMass_formula]
  simp only [spectrumHessian,scaledHessian,scaledWeight,Fintype.sum_prod_type]
  rfl

end GI
