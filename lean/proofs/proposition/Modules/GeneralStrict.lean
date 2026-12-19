import MixingWeights
import TwoStrict

open Finset Set
open scoped BigOperators

namespace GI

variable {n : ℕ}

lemma perm_product_bound {ι : Type} [Fintype ι] (c : ι→ℝ)
    (σ : ι→Equiv.Perm (Fin n)) (w f : Fin n→ℝ)
    (hc : ∀ k,0≤c k) (hs : ∑ k,c k=1) (hw : Antitone w) (hf : Antitone f) :
    (∑ i,(∑ k,c k*w (σ k i))*(∑ l,c l*f (σ l i)))≤∑ i,w i*f i := by
  let N := ∑ i,w i*f i
  have hpair (k l : ι) : (∑ i,w (σ k i)*f (σ l i))≤N := by
    let τ := (σ k).symm.trans (σ l)
    have he : (∑ i,w (σ k i)*f (σ l i))=∑ i,w i*f (τ i) := by
      have h := Equiv.sum_comp (σ k) (fun i => w i*f (τ i))
      simpa [τ] using h
    rw [he]
    exact (hw.monovary hf).sum_mul_comp_perm_le_sum_mul
  calc
    _ = ∑ i : Fin n,∑ k,∑ l,(c k*c l)*(w (σ k i)*f (σ l i)) := by
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    _ = ∑ k,∑ l,(c k*c l)*(∑ i,w (σ k i)*f (σ l i)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ k,∑ l,(c k*c l)*N := by
      exact sum_le_sum (fun k _ => sum_le_sum (fun l _ =>
        mul_le_mul_of_nonneg_left (hpair k l) (mul_nonneg (hc k) (hc l))))
    _ = N := by
      simp_rw [mul_assoc,←mul_sum,←sum_mul,hs,one_mul]

lemma general_curvature_strict (p : ℝ) (x y : Fin n→ℝ) (hn : 3≤n)
    (hp : 1<p) (hp' : p<2) (hx : gibiliscoIsola42Spectrum x)
    (hy : gibiliscoIsola42Spectrum y) (hm : gibiliscoIsola42MoreMixed x y) (hne : x≠y) :
    gibiliscoIsola42ScalarCurvature p x < gibiliscoIsola42ScalarCurvature p y := by
  classical
  obtain ⟨ι,inst,c,σ,hc,hc1,hxy⟩ := mixture_representation x y hx hy hm
  let := inst
  let w := mixedWeight p y c σ
  let f := mixedMass p y c σ
  let e := fun i => scaledWeight p (x i)-w i
  let W := weightTotal p y
  let N := massTotal p y
  let δ := ∑ i,e i
  have hW : 0<W := weightTotal_pos p y (by linarith) hy.2.1 (by omega)
  have hN : 0<N := massTotal_pos p y hp hy.2.1 (by omega)
  have he (i : Fin n) : 0≤e i :=
    sub_nonneg.mpr (mixedWeight_le p x y c σ hp hp' hx.2.1 hy.2.1 hc hc1 hxy i)
  have hδ : 0<δ := by
    obtain ⟨i,hi⟩ := mixedWeight_strict_some p x y c σ hp hp' hx hy hc hc1 hxy hne
    exact (show 0<e i from sub_pos.mpr hi).trans_le (single_le_sum (fun j _ => he j) (mem_univ i))
  have hWx : weightTotal p x=W+δ := by
    unfold δ e
    rw [sum_sub_distrib]
    have hw := mixedWeight_total p y c σ hc1
    change (∑ i,w i)=W at hw
    rw [hw]
    change weightTotal p x=W+(weightTotal p x-W)
    ring
  have hwanti : Antitone (fun i => scaledWeight p (y i)) := by
    intro i j hij
    exact scaledWeight_mono p _ _ hp (hy.2.1 j) (hy.1 hij)
  have hprod : (∑ i,w i*f i)≤N :=
    perm_product_bound c σ _ _ hc hc1 hwanti (mass_antitone p y hp hp' hy.2.1 hy.1)
  have hfb (i : Fin n) : f i≤2*N/W := by
    change (∑ k,c k*deletedMass p y (σ k i))≤_
    calc
      _ ≤ ∑ k,c k*(2*N/W) := sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (uniform_mass_bound p y hp hp' hy.2.1 hy.1 hn (σ k i)) (hc k))
      _ = _ := by rw [←sum_mul,hc1,one_mul]
  have hf (i : Fin n) : deletedMass p x i≤f i :=
    mixedMass_le p x y c σ hp hp' hy.2.1 hc hc1 hxy i
  have hNx : massTotal p x≤N+δ*(2*N/W) := by
    unfold massTotal at ⊢
    calc
      _ ≤ ∑ i,scaledWeight p (x i)*f i := sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hf i) (scaledWeight_pos p _ (by linarith) (hx.2.1 i)).le)
      _ = (∑ i,w i*f i)+∑ i,e i*f i := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold e
        ring
      _ ≤ N+δ*(2*N/W) := add_le_add hprod (by
        unfold δ
        rw [sum_mul]
        exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfb i) (he i)))
  rw [curvature_mass p x hp hx.2.1 (by omega),curvature_mass p y hp hy.2.1 (by omega),hWx]
  apply (div_le_div_of_nonneg_right hNx (sq_nonneg _)).trans_lt
  change (N+δ*(2*N/W))/(W+δ)^2 < N/W^2
  apply (div_lt_div_iff₀ (sq_pos_of_pos (add_pos hW hδ)) (sq_pos_of_pos hW)).mpr
  have hδpos : 0<N*δ^2 := mul_pos hN (sq_pos_of_pos hδ)
  calc
    (N+δ*(2*N/W))*W^2 = N*(W+δ)^2-N*δ^2 := by field_simp [hW.ne']; ring
    _ < _ := by linarith

end GI
