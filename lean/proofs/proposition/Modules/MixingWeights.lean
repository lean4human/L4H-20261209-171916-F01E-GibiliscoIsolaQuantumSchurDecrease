import WeightedMass
import Majorization

open Finset Set
open scoped BigOperators

namespace GI

variable {n : ℕ}

lemma mixture_representation (x y : Fin n→ℝ) (hx : gibiliscoIsola42Spectrum x)
    (hy : gibiliscoIsola42Spectrum y) (hm : gibiliscoIsola42MoreMixed x y) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι→ℝ) (σ : ι→Equiv.Perm (Fin n)),
      (∀ k,0≤c k) ∧ (∑ k,c k)=1 ∧ ∀ i, (∑ k,c k*y (σ k i))=x i := by
  obtain ⟨ι,inst,c,z,hc,hs,hz,hxsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp (majorization_convexHull x y hx hy hm)
  choose σ hσ using hz
  refine ⟨ι,inst,c,σ,hc,hs,?_⟩
  intro i
  have he := congrFun hxsum i
  simpa only [←hσ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using he

lemma sorted_perm_identical (x y : Fin n→ℝ) (hx : Antitone x) (hy : Antitone y)
    (σ : Equiv.Perm (Fin n)) (he : x=y∘σ) : x=y := by
  let f : Fin n→ℝ := fun i => -y i
  have hf : Monotone f := fun i j hij => neg_le_neg (hy hij)
  have hcomp : Monotone (f∘σ) := by
    intro i j hij
    change -y (σ i)≤-y (σ j)
    have hxi := congrFun he i
    have hxj := congrFun he j
    change x i=y (σ i) at hxi
    change x j=y (σ j) at hxj
    rw [←hxi,←hxj]
    exact neg_le_neg (hx hij)
  have hsort : Tuple.sort f=Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr hf
  have h := (Tuple.comp_sort_eq_comp_iff_monotone (f:=f) (σ:=σ)).mpr hcomp
  rw [hsort,Equiv.coe_refl,Function.comp_id] at h
  ext i
  have hn := congrFun h i
  have he' := congrFun he i
  change x i=y (σ i) at he'
  change -y (σ i) = -y i at hn
  linarith

section Mixtures

variable {ι : Type} [Fintype ι]
variable (p : ℝ) (x y : Fin n → ℝ) (c : ι → ℝ) (σ : ι → Equiv.Perm (Fin n))

noncomputable def mixedWeight (i : Fin n) : ℝ :=
  ∑ k,c k * scaledWeight p (y (σ k i))

noncomputable def mixedMass (i : Fin n) : ℝ :=
  ∑ k,c k * deletedMass p y (σ k i)

lemma mixedWeight_total (hc : ∑ k,c k=1) :
    ∑ i,mixedWeight p y c σ i=weightTotal p y := by
  unfold mixedWeight weightTotal
  rw [sum_comm]
  simp_rw [←mul_sum]
  have he (k : ι) : (∑ i, scaledWeight p (y (σ k i))) = ∑ i,scaledWeight p (y i) :=
    Equiv.sum_comp (σ k) (fun i => scaledWeight p (y i))
  simp_rw [he]
  rw [←sum_mul,hc,one_mul]

lemma mixedMass_le (hp : 1<p) (hp' : p<2) (hy : ∀ i,0<y i)
    (hc : ∀ k,0≤c k) (hc1 : ∑ k,c k=1)
    (hxy : ∀ i,(∑ k,c k*y (σ k i))=x i) (i : Fin n) :
    deletedMass p x i ≤ mixedMass p y c σ i := by
  have he : ∑ k,c k • (y ∘ σ k)=x := by
    ext j
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hxy j
  have hj := (deletedMass_convex p hp hp' i).map_sum_le (t:=univ) (w:=c)
    (p:=fun k => y ∘ σ k) (fun k _ => hc k) hc1 (fun k _ j => hy _)
  rw [he] at hj
  simpa [mixedMass,smul_eq_mul,deletedMass_perm] using hj

lemma mixedWeight_le (hp : 1<p) (hp' : p<2) (hx : ∀ i,0<x i) (hy : ∀ i,0<y i)
    (hc : ∀ k,0≤c k) (hc1 : ∑ k,c k=1)
    (hxy : ∀ i,(∑ k,c k*y (σ k i))=x i) (i : Fin n) :
    mixedWeight p y c σ i ≤ scaledWeight p (x i) := by
  have hp0 : 0<p := by linarith
  let r := 2*(p-1)/p
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hj := (Real.strictConcaveOn_rpow hr hr1).concaveOn.le_map_sum
    (t:=univ) (w:=c) (p:=fun k => y (σ k i)) (fun k _ => hc k) hc1 (fun k _ => (hy _).le)
  have he : (∑ k,c k • y (σ k i))=x i := by simpa only [smul_eq_mul] using hxy i
  rw [he] at hj
  change (∑ k,c k * (y (σ k i))^r) ≤ (x i)^r at hj
  unfold mixedWeight
  simp_rw [scaledWeight_form p _ hp0 (hy _),scaledWeight_form p (x i) hp0 (hx i)]
  change (∑ k,c k*(p^(2*(p-1))*(y (σ k i))^r))≤p^(2*(p-1))*(x i)^r
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hp0.le (2*(p-1)))
  rw [mul_sum] at hmul
  simpa only [mul_left_comm] using hmul

lemma mixedWeight_strict_some (hp : 1<p) (hp' : p<2)
    (hx : gibiliscoIsola42Spectrum x) (hy : gibiliscoIsola42Spectrum y)
    (hc : ∀ k,0≤c k) (hc1 : ∑ k,c k=1)
    (hxy : ∀ i,(∑ k,c k*y (σ k i))=x i) (hne : x≠y) :
    ∃ i,mixedWeight p y c σ i < scaledWeight p (x i) := by
  have hp0 : 0<p := by linarith
  let r := 2*(p-1)/p
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hex : ∃ k,c k≠0 := by
    by_contra! h
    simp [h] at hc1
  obtain ⟨k,hk⟩ := hex
  have hnot : x≠y∘σ k := fun he => hne (sorted_perm_identical x y hx.1 hy.1 (σ k) he)
  obtain ⟨i,hi⟩ : ∃ i,y (σ k i)≠x i := by
    by_contra! hall
    apply hnot
    ext i
    exact (hall i).symm
  refine ⟨i,?_⟩
  have he : (∑ k,c k • y (σ k i))=x i := by simpa only [smul_eq_mul] using hxy i
  have hmem : ∀ k∈(univ : Finset ι),y (σ k i)∈Ici (0:ℝ) := fun k _ => (hy.2.1 _).le
  have hh := ((Real.strictConcaveOn_rpow hr hr1).lt_map_sum_iff_of_nonneg'
    (t:=univ) (w:=c) (p:=fun k => y (σ k i)) (fun k _ => hc k) hc1 hmem).mpr
      ⟨k,mem_univ _,hk,by rw [he]; exact hi⟩
  rw [he] at hh
  change (∑ k,c k*(y (σ k i))^r)<(x i)^r at hh
  unfold mixedWeight
  simp_rw [scaledWeight_form p _ hp0 (hy.2.1 _),scaledWeight_form p (x i) hp0 (hx.2.1 i)]
  change (∑ k,c k*(p^(2*(p-1))*(y (σ k i))^r))<p^(2*(p-1))*(x i)^r
  have hmul := mul_lt_mul_of_pos_left hh (Real.rpow_pos_of_pos hp0 (2*(p-1)))
  rw [mul_sum] at hmul
  simpa only [mul_left_comm] using hmul

end Mixtures
end GI
