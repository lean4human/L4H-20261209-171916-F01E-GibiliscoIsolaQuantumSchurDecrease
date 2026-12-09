# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict Schur decrease of quantum α-geometry scalar curvature (Gibilisco–Isola Conjecture 4.2, first clause)

## Original statement

    Show that for every integer $n\ge 2$ and every real $p\in(1,2)$, the scalar curvature $\mathrm{Scal}_p$ of the quantum $\alpha$-geometry on $\mathcal{D}_n^1$ is strictly Schur-decreasing in the authors' mixing order. Thus for $\rho,\sigma\in\mathcal{D}_n^1$ with $\rho\succ\sigma$,
    $$
    \mathrm{Scal}_p(\rho)\le \mathrm{Scal}_p(\sigma).
    $$
    The inequality is strict whenever the two spectra, counted with multiplicity, differ.

## Source or original work

    Paolo Gibilisco and Tommaso Isola, On the monotonicity of scalar curvature in classical and quantum information geometry, arXiv:math-ph/0407007v2, 8 October 2004. §4.3, Conjecture 4.2, first clause, printed and PDF p. 11. Definitions 4.5–4.6 specify the quantum geometry and its scalar curvature.

## Definitions and assumptions

    The set $\mathcal{D}_n^1$ consists of positive definite Hermitian $n\times n$ complex matrices of trace $1$. The metric is induced by pulling back the Hilbert–Schmidt inner product on the real space of Hermitian matrices along $A_p(\rho)=p\rho^{1/p}$, where $p=2/(1-\alpha)$ and the matrix power is defined by spectral calculus. Write $\lambda_i^\downarrow(\rho)$ for the eigenvalues in decreasing order, counted with multiplicity. The order $\rho\succ\sigma$ means that $\rho$ is at least as mixed as $\sigma$, that is,
    $$
    \sum_{i=1}^{k}\lambda_i^\downarrow(\rho)\le
    \sum_{i=1}^{k}\lambda_i^\downarrow(\sigma)
    \qquad (1\le k<n).
    $$
    Both full sums equal $1$.
