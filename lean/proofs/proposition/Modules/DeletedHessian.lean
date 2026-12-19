import ProductConvex
import WeightMonotone

open scoped BigOperators
open Finset Set

namespace GI

variable {n : ℕ}

noncomputable def spectrumHessian (p : ℝ) (x : Fin n → ℝ) (a : Fin n × Fin n) :=
  scaledHessian p (x a.1) (x a.2)

noncomputable def deletedMass (p : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ a ∈ univ.erase (i,i), ∑ b ∈ (univ.erase (i,i)).erase a,
    spectrumHessian p x a * spectrumHessian p x b

lemma offDiagonalMass_formula {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s.erase a, h a * h b) = (∑ a ∈ s, h a)^2 - ∑ a ∈ s, (h a)^2 := by
  rw [pow_two,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [pow_two,←Finset.mul_sum,←mul_sub,Finset.sum_erase_eq_sub ha]

lemma deletedMass_formula (p : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    deletedMass p x i =
      ((∑ a, spectrumHessian p x a)-spectrumHessian p x (i,i))^2 -
        ((∑ a, (spectrumHessian p x a)^2)-(spectrumHessian p x (i,i))^2) := by
  rw [deletedMass,offDiagonalMass_formula,Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]

lemma deletedMass_perm (p : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    deletedMass p (x ∘ σ) i = deletedMass p x (σ i) := by
  simp only [deletedMass_formula,spectrumHessian,Function.comp_apply]
  let e := Equiv.prodCongr σ σ
  have h1 : (∑ a : Fin n × Fin n, scaledHessian p (x (σ a.1)) (x (σ a.2))) =
      ∑ a : Fin n × Fin n, scaledHessian p (x a.1) (x a.2) :=
    Equiv.sum_comp e (fun a => scaledHessian p (x a.1) (x a.2))
  have h2 : (∑ a : Fin n × Fin n, (scaledHessian p (x (σ a.1)) (x (σ a.2)))^2) =
      ∑ a : Fin n × Fin n, (scaledHessian p (x a.1) (x a.2))^2 :=
    Equiv.sum_comp e (fun a => (scaledHessian p (x a.1) (x a.2))^2)
  rw [h1,h2]

lemma positiveSpectrum_convex : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} := by
  intro x hx y hy α β hα hβ hab i
  exact positive_mix (x i) (y i) α β (hx i) (hy i) hα hβ hab

lemma deletedMass_convex (p : ℝ) (hp : 1<p) (hp' : p<2) (i : Fin n) :
    ConvexOn ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} (fun x => deletedMass p x i) := by
  refine ⟨positiveSpectrum_convex, ?_⟩
  intro x hx y hy α β ha hb hab
  simp only [deletedMass,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact hessian_product_convex p (x a.1) (x a.2) (y a.1) (y a.2)
    (x b.1) (x b.2) (y b.1) (y b.2) α β hp hp' (hx _) (hx _) (hy _) (hy _)
    (hx _) (hx _) (hy _) (hy _) ha hb hab

lemma deletedMass_pos (p : ℝ) (x : Fin n → ℝ) (hp : 1<p)
    (hx : ∀ i, 0<x i) (hn : 2≤n) (i : Fin n) : 0 < deletedMass p x i := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j ≠ k := by
    intro h
    have he := congrArg Fin.val h
    simp [j,k] at he
  have hj : (j,k) ∈ univ.erase (i,i) := by
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro h
    exact hjk ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  have hk : (k,j) ∈ (univ.erase (i,i)).erase (j,k) := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · intro h
      exact hjk (congrArg Prod.snd h)
    · intro h
      exact hjk ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm)
  have hpos (a : Fin n × Fin n) : 0<spectrumHessian p x a :=
    scaledHessian_pos p _ _ hp (hx _) (hx _)
  unfold deletedMass
  exact (mul_pos (hpos (j,k)) (hpos (k,j))).trans_le
    ((single_le_sum (fun b _ => (mul_pos (hpos (j,k)) (hpos b)).le) hk).trans
      (single_le_sum (fun a _ => sum_nonneg (fun b _ => (mul_pos (hpos a) (hpos b)).le)) hj))

end GI
