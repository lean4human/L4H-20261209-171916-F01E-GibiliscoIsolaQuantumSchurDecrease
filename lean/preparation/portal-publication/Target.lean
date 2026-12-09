import Mathlib

open scoped BigOperators

/-- A faithful trace-one spectrum, listed in decreasing order. -/
def gibiliscoIsola42Spectrum {n : ℕ} (spectrum : Fin n → ℝ) : Prop :=
  Antitone spectrum ∧ (∀ i, 0 < spectrum i) ∧ (∑ i, spectrum i) = 1

/-- The paper's mixing order on decreasing trace-one spectra. -/
def gibiliscoIsola42MoreMixed {n : ℕ} (mixed lessMixed : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n →
    (∑ i : Fin n, if i.val < k then mixed i else 0) ≤
      (∑ i : Fin n, if i.val < k then lessMixed i else 0)

/-- The Hessian coefficient of trace of the p-th power divided by p.
At coinciding eigenvalues it is the derivative of x ↦ x^(p-1). -/
noncomputable def gibiliscoIsola42Hessian (p x y : ℝ) : ℝ := by
  classical
  exact if x = y then
    (p - 1) * Real.rpow x (p - 2)
  else
    (Real.rpow x (p - 1) - Real.rpow y (p - 1)) / (x - y)

/-- Scalar curvature of the quantum alpha geometry in spectral coordinates.
The ordered-pair sums count both real Hermitian directions for each
off-diagonal pair. The normal lies in the diagonal subspace. -/
noncomputable def gibiliscoIsola42ScalarCurvature {n : ℕ}
    (p : ℝ) (spectrum : Fin n → ℝ) : ℝ :=
  let x : Fin n → ℝ := fun i => p * Real.rpow (spectrum i) (1 / p)
  let gradient : Fin n → ℝ := fun i => Real.rpow (x i) (p - 1)
  let hessian : Fin n → Fin n → ℝ := fun i j => gibiliscoIsola42Hessian p (x i) (x j)
  let gradientSq : ℝ := ∑ i, (gradient i) ^ 2
  let hessianTrace : ℝ := ∑ i, ∑ j, hessian i j
  let hessianSquareTrace : ℝ := ∑ i, ∑ j, (hessian i j) ^ 2
  let normalHessian : ℝ := (∑ i, (gradient i) ^ 2 * hessian i i) / gradientSq
  let normalHessianSquare : ℝ := (∑ i, (gradient i) ^ 2 * (hessian i i) ^ 2) / gradientSq
  let tangentTrace : ℝ := hessianTrace - normalHessian
  let tangentSquareTrace : ℝ := hessianSquareTrace - 2 * normalHessianSquare + normalHessian ^ 2
  (tangentTrace ^ 2 - tangentSquareTrace) / gradientSq

/-- Gibilisco–Isola Conjecture 4.2, first clause, arXiv:math-ph/0407007v2. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (p : ℝ), 1 < p → p < 2 →
      ∀ (mixed lessMixed : Fin n → ℝ),
        gibiliscoIsola42Spectrum mixed →
        gibiliscoIsola42Spectrum lessMixed →
        gibiliscoIsola42MoreMixed mixed lessMixed →
        gibiliscoIsola42ScalarCurvature p mixed ≤
          gibiliscoIsola42ScalarCurvature p lessMixed ∧
        (mixed ≠ lessMixed →
          gibiliscoIsola42ScalarCurvature p mixed <
            gibiliscoIsola42ScalarCurvature p lessMixed)
