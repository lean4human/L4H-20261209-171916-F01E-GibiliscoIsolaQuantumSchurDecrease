import Target

open scoped BigOperators
open Finset Set

namespace GI

variable {n : ℕ}

def extendFin (f : Fin n→ℝ) (k : ℕ) : ℝ :=
  if h : k<n then f ⟨k,h⟩ else 0

@[simp] lemma extendFin_val (f : Fin n→ℝ) (i : Fin n) : extendFin f i.val=f i := by
  simp [extendFin,i.isLt]

lemma prefix_fin_eq_range (f : Fin n→ℝ) (k : ℕ) (hk : k≤n) :
    (∑ i : Fin n, if i.val<k then f i else 0) =
      ∑ j ∈ Finset.range k, extendFin f j := by
  have h : (∑ i : Fin n, if i.val<k then f i else 0) =
      ∑ i : Fin n, (if i.val<k then extendFin f i.val else 0) := by simp
  rw [h,Fin.sum_univ_eq_sum_range (fun i : ℕ => if i<k then extendFin f i else 0) n]
  rw [←Finset.sum_filter]
  congr 1
  ext i
  simp
  omega

lemma abel_on_fin (x y c : Fin n→ℝ)
    (hs : (∑ i,x i)=∑ i,y i) (hm : gibiliscoIsola42MoreMixed x y)
    (hc : Antitone c) :
    (∑ i,x i*c i)≤∑ i,y i*c i := by
  let C := ∑ i, |c i|
  let g : Fin n→ℝ := fun i => c i+C
  have hC (i : Fin n) : -c i≤C :=
    (neg_le_abs _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i))
  have hg (i : Fin n) : 0≤g i := by dsimp [g]; linarith [hC i]
  have hga : Antitone g := by
    intro i j hij
    dsimp [g]
    linarith [hc hij]
  have hpref : ∀ k≤n, ∑ i∈Finset.range k,extendFin x i ≤ ∑ i∈Finset.range k,extendFin y i := by
    intro k hk
    rw [←prefix_fin_eq_range x k hk,←prefix_fin_eq_range y k hk]
    by_cases h0 : k=0
    · simp [h0]
    by_cases hn : k=n
    · subst k
      simpa using hs.le
    · exact hm k (by omega) (by omega)
  have hgn : 0≤extendFin g := by
    intro i
    unfold extendFin
    split
    · exact hg _
    · exact le_rfl
  have hgant : AntitoneOn (extendFin g) (Set.Iio n) := by
    intro i hi j hj hij
    change i<n at hi
    change j<n at hj
    simpa [extendFin,hi,hj] using hga (show (⟨i,hi⟩:Fin n)≤⟨j,hj⟩ from hij)
  have h := Finset.sum_mul_le_sum_mul_of_sum_range_le hpref hgn hgant
  have hconvert (s : Fin n→ℝ) :
      (∑ j∈Finset.range n,extendFin s j*extendFin g j)=∑ i:Fin n,s i*g i := by
    rw [←Fin.sum_univ_eq_sum_range (fun i => extendFin s i*extendFin g i) n]
    simp
  rw [hconvert x,hconvert y] at h
  simp only [g,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hs,add_le_add_iff_right] at h
  exact h

lemma sorted_support (x y c : Fin n→ℝ)
    (hx : Antitone x) (hy : Antitone y) (hs : (∑ i,x i)=∑ i,y i)
    (hm : gibiliscoIsola42MoreMixed x y) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i,c i*x i ≤ ∑ i,c i*y (σ i) := by
  let τ := Tuple.sort (fun i => -c i)
  let d : Fin n→ℝ := fun i => c (τ i)
  have hd : Antitone d := by
    intro i j hij
    have h := (Tuple.monotone_sort (fun i => -c i)) hij
    change -c (τ i)≤-c (τ j) at h
    exact neg_le_neg_iff.mp h
  refine ⟨τ.symm,?_⟩
  have hr : (∑ i,d i*x (τ i))≤∑ i,d i*x i :=
    (hd.monovary hx).sum_mul_comp_perm_le_sum_mul (σ:=τ)
  have hf := abel_on_fin x y d hs hm hd
  have hr1 : ∑ i,c i*x i = ∑ i,d i*x (τ i) := by
    unfold d
    exact (Equiv.sum_comp τ (fun i => c i*x i)).symm
  have hr2 : ∑ i,c i*y (τ.symm i) = ∑ i,d i*y i := by
    unfold d
    calc
      _ = ∑ i,c (τ i)*y (τ.symm (τ i)) := (Equiv.sum_comp τ (fun i => c i*y (τ.symm i))).symm
      _ = _ := by simp
  rw [hr1,hr2]
  exact hr.trans (by simpa only [mul_comm] using hf)

theorem majorization_convexHull (x y : Fin n→ℝ) (hx : gibiliscoIsola42Spectrum x)
    (hy : gibiliscoIsola42Spectrum y) (hm : gibiliscoIsola42MoreMixed x y) :
    x∈convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ) := by
  classical
  let S := Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ
  have hS : S.Finite := Set.finite_range _
  by_contra hnot
  obtain ⟨f,u,hF,hx'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (hS.isClosed_convexHull (𝕜:=ℝ)) hnot
  let c : Fin n→ℝ := fun i => f (Pi.single i 1)
  have hf (z : Fin n→ℝ) : f z=∑ i,c i*z i := by
    have he : z=∑ i:Fin n,z i • Pi.single i (1:ℝ) := by
      ext i
      simp [Pi.single_apply,Finset.sum_apply]
    conv_lhs => rw [he]
    simp [c,mul_comm]
  obtain ⟨σ,hσ⟩ := sorted_support x y c hx.1 hy.1 (hx.2.2.trans hy.2.2.symm) hm
  have hh : y∘σ∈convexHull ℝ S := subset_convexHull ℝ S (Set.mem_range_self σ)
  have hl := hF (y∘σ) hh
  rw [hf] at hl hx'
  exact (not_le_of_gt (lt_trans hl hx')) hσ

end GI
