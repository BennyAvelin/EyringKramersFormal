# EyringKramersFormal

[![Build](https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/build.yml/badge.svg)](https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/build.yml)
[![Kernel replay](https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/kernel-replay.yml/badge.svg)](https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/kernel-replay.yml)

A Lean 4 / Mathlib formalization of sharp Eyring–Kramers asymptotics for the reversible diffusion
$\mathrm dX_t = -\nabla U(X_t)\ \mathrm dt + \sqrt{2\varepsilon}\ \mathrm dW_t$ on $\mathbb R^d$,
$d \ge 2$, with a smooth confining potential $U$ that has two nondegenerate minima and one
index-one saddle. The library proves full asymptotic expansions, to every finite order in the
noise $\varepsilon$, of the capacity between the two wells and of the mean hitting time of the
second well, uniformly for starting points in compact subsets of the first well. It also proves
a relative $O(\varepsilon)$ geometric capacity formula (weighted distance and separating area),
explicit formulas for the first coefficients (the first-order coefficients also in terms of the
third and fourth derivatives of $U$), a two-dimensional example showing that the
$O(\varepsilon)$ error terms are sharp, and a quartic double-well example whose prefactor series
diverges. The mean hitting time is characterized analytically through the Poisson equation of
the generator; the stochastic process itself is not formalized. All 23 main theorems are proved.
Each of them depends only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`, and the kernel replays every module of the library.

This README states the setting, the definitions and the main theorems. It is meant to be read
on its own; the Lean files linked below are the authoritative statements.

## Contents

- [Setting and definitions](#setting-and-definitions)
- [Main theorems](#main-theorems)
- [Verification](#verification)
- [Repository layout](#repository-layout)
- [Dependencies and attribution](#dependencies-and-attribution)
- [License](#license)

## Setting and definitions

All definitions are in [`EyringKramer/Frozen/Defs/`](EyringKramer/Frozen/Defs), one per file,
in the namespace `EyringKramer`. Each Lean name below links to its file.

### Conventions

- $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)` with coordinates $x_0,\dots,x_{d-1}$, the
  Euclidean norm $|x|$ and Lebesgue measure $\mathrm dx$. Polynomials are elements of
  `MvPolynomial (Fin d) ℝ` in the standard coordinates $\xi_0,\dots,\xi_{d-1}$; for a
  polynomial $q$, $\nabla q$ and $\Delta q$ are formal derivatives.
- The noise parameter ranges over $\varepsilon \in (0,1]$ (the subtype `Ioc (0 : ℝ) 1`).
  "For $\varepsilon \le \varepsilon_0$" therefore always means
  $0 \lt \varepsilon \le \min(\varepsilon_0, 1)$.
- Capacity, weighted distance and separating area are defined as infima in $[0,\infty]$
  (`ℝ≥0∞`) and enter the theorems through `ENNReal.toReal`, which sends $\infty$ to $0$; Lean's
  real division satisfies $x/0 = 0$, and the Bochner integral of a non-integrable function is
  $0$. In every asymptotic estimate below the right-hand side
  of the bound tends to $0$ while the expansion tends to $1$, so for small $\varepsilon$ the bounds
  force the quantities involved to be finite and nonzero; the conventions do not weaken the
  statements.
- An estimate $X(\varepsilon) = Y(\varepsilon) + O(\varepsilon^k)$ in a theorem below always
  means precisely: there are constants $C$ and $\varepsilon_0 \gt 0$ such that
  $|X(\varepsilon) - Y(\varepsilon)| \le C\varepsilon^k$ for all
  $\varepsilon \le \varepsilon_0$. The constants may depend on every object fixed before the
  estimate, and only on those.

### The potential

[`hessianMatrix`](EyringKramer/Frozen/Defs/HessianMatrix.lean) `U hU x` is the Hessian matrix
$D^2U(x) = (\partial_i\partial_j U(x))_{i,j}$ of a smooth $U$ in the standard basis.

[`IsEKPotential`](EyringKramer/Frozen/Defs/IsEKPotential.lean) `U mA mB z` is the standing
assumption on $U : \mathbb R^d \to \mathbb R$ and three points $m_a, m_b, z$:

1. $d \ge 2$ and $U \in C^\infty(\mathbb R^d)$;
2. quadratic growth: $U(x) \ge c|x|^2 - C$ for some $c \gt 0$ and $C \in \mathbb R$;
3. confinement: $\tfrac14|\nabla U(x)|^2 - \tfrac12\Delta U(x) \ge 1$ for all $x$ outside some
   compact set;
4. the critical points of $U$ are exactly $m_a$, $m_b$ and $z$, and these three points are
   distinct;
5. $m_a$ and $m_b$ are local minima with $\det D^2U(m_a) \ne 0$ and $\det D^2U(m_b) \ne 0$;
6. $\det D^2U(z) \ne 0$ and the characteristic polynomial of $D^2U(z)$ has exactly one negative
   root counted with multiplicity (index one);
7. $H := U(z) \gt \max(U(m_a), U(m_b))$.

[`EKPotential d`](EyringKramer/Frozen/Defs/EKPotential.lean) bundles $U$, $m_a$, $m_b$, $z$
(fields `U`, `mA`, `mB`, `z`) with a proof of `IsEKPotential`. Throughout, `V : EKPotential d`
is fixed, $H = U(z)$, $H_a = D^2U(m_a)$ and $H_z = D^2U(z)$.

### Wells and terminals

[`wellA`](EyringKramer/Frozen/Defs/WellA.lean) and
[`wellB`](EyringKramer/Frozen/Defs/WellB.lean) are $\Omega_a$ and $\Omega_b$, the connected
components of the sublevel set $\lbrace U \lt H\rbrace$ containing $m_a$ and $m_b$.

[`IsSmoothBoundedDomain`](EyringKramer/Frozen/Defs/IsSmoothBoundedDomain.lean) `D`: $D$ is open,
connected and bounded, and near every boundary point $x$ there are a neighborhood $W$ and a
$C^\infty$ function $\varphi$ with $D\varphi \ne 0$ on $W$ and
$D \cap W = \lbrace \varphi \lt 0\rbrace \cap W$.

[`Terminals V`](EyringKramer/Frozen/Defs/Terminals.lean) is a pair of sets
$A, B \subseteq \mathbb R^d$ (fields `A`, `B`) such that

- $A = \overline{D_A}$ and $B = \overline{D_B}$ for bounded smooth domains $D_A, D_B$;
- $A \cap B = \emptyset$;
- $m_a \in \mathrm{int}\ A$, $A \subseteq \Omega_a$, $m_b \in \mathrm{int}\ B$,
  $B \subseteq \Omega_b$ (so $A$ and $B$ are compact subsets of the open wells);
- $\mathbb R^d \setminus B$ is connected.

Throughout, `Tm : Terminals V` is fixed and its sets are written $A$, $B$.

### Gibbs measure and capacity

[`gibbs`](EyringKramer/Frozen/Defs/Gibbs.lean) `V ε` is the unnormalized Gibbs measure
$\mu_\varepsilon(\mathrm dx) = e^{-U(x)/\varepsilon}\ \mathrm dx$.

[`IsWeakGradient`](EyringKramer/Frozen/Defs/IsWeakGradient.lean) `u g`:
$u : \mathbb R^d \to \mathbb R$ and $g : \mathbb R^d \to \mathbb R^d$ are locally integrable and
$\int u\ \partial_v\varphi\ \mathrm dx = -\int (g\cdot v)\ \varphi\ \mathrm dx$ for every
$\varphi \in C_c^\infty(\mathbb R^d)$ and every direction $v \in \mathbb R^d$.

[`capacity`](EyringKramer/Frozen/Defs/Capacity.lean) `Tm ε` is the capacity

$$
\mathrm{ca}\mathrm p_\varepsilon(A,B) = \inf\Bigl\lbrace \varepsilon\int |g|^2\ \mathrm d\mu_\varepsilon \mathrel{:}
g \text{ a weak gradient of } u,\ u, g \in L^2(\mu_\varepsilon),\quad
u = 1 \text{ a.e. on } \mathrm{int}\ A,\ u = 0 \text{ a.e. on } \mathrm{int}\ B \Bigr\rbrace
\in [0,\infty].
$$

### Generator and mean hitting time

The generator of the diffusion is $\mathcal L_\varepsilon = \varepsilon\Delta - \nabla U\cdot\nabla$.
The diffusion itself is not formalized: the mean hitting time $x \mapsto \mathbb E_x\tau_B$ is
characterized analytically as the minimal nonnegative solution of the Poisson problem
$-\mathcal L_\varepsilon T = 1$ off $B$, $T = 0$ on $B$.

[`IsNonnegPoissonSolution`](EyringKramer/Frozen/Defs/IsNonnegPoissonSolution.lean) `Tm ε T`:
$T : \mathbb R^d \to \mathbb R$ is continuous, $T = 0$ on $B$, $T$ is $C^2$ on the open set
$\mathbb R^d \setminus B$ and satisfies
$\varepsilon\Delta T - \nabla U\cdot\nabla T = -1$ there, and $T \ge 0$ everywhere.

[`IsMeanHittingTime`](EyringKramer/Frozen/Defs/IsMeanHittingTime.lean) `Tm ε T`: $T$ is a
nonnegative Poisson solution in the above sense and $T \le S$ pointwise for every other
nonnegative Poisson solution $S$. Existence and uniqueness is the theorem
[`meanHittingTime_existsUnique`](#meanhittingtime_existsunique). We write $T_\varepsilon$ for it.

### Weighted distance and separating area

[`IsPiecewiseC1`](EyringKramer/Frozen/Defs/IsPiecewiseC1.lean) `γ`: there is a partition
$0 = t_0 \lt t_1 \lt \dots \lt t_n = 1$ such that $\gamma : \mathbb R \to \mathbb R^d$ is $C^1$ on
each closed interval $[t_i, t_{i+1}]$.

[`weightedDist`](EyringKramer/Frozen/Defs/WeightedDist.lean) `Tm ε` is the weighted distance

$$
d_\varepsilon(A,B) = \inf_\gamma \int_0^1 e^{U(\gamma(t))/\varepsilon}\ |\gamma'(t)|\ \mathrm dt \in [0,\infty],
$$

over piecewise $C^1$ paths $\gamma$ with $\gamma(0) \in A$ and $\gamma(1) \in B$.

[`IsC1Hypersurface`](EyringKramer/Frozen/Defs/IsC1Hypersurface.lean) `S`: $S$ is a closed subset
of $\mathbb R^d$ (not necessarily compact) and near each of its points it is the zero set of a
$C^1$ function with nonvanishing derivative.

[`separatingSurfaces`](EyringKramer/Frozen/Defs/SeparatingSurfaces.lean) `A B` is the family
$\mathcal S(A,B)$ of closed embedded $C^1$ hypersurfaces $\Sigma$ with
$\Sigma \cap (A\cup B) = \emptyset$ that meet every piecewise $C^1$ path $\gamma$ with
$\gamma(0) \in A$, $\gamma(1) \in B$ at some $t \in [0,1]$.

[`minCut`](EyringKramer/Frozen/Defs/MinCut.lean) `Tm ε` is the separating area

$$
V_\varepsilon(A,B) = \inf_{\Sigma \in \mathcal S(A,B)} \int_\Sigma e^{-U/\varepsilon}\ \mathrm d\mathcal H^{d-1} \in [0,\infty],
$$

with $\mathcal H^{d-1}$ the Hausdorff measure normalized to agree with Lebesgue measure on
hyperplanes (Mathlib's `μHE[d - 1]`).

### Saddle data

- [`saddleProj`](EyringKramer/Frozen/Defs/SaddleProj.lean) `V` is the spectral projection
  $\Pi = \mathbf 1_{(-\infty,0)}(H_z)$ onto the negative eigenspace of $H_z$ (continuous
  functional calculus).
- [`saddleAxis`](EyringKramer/Frozen/Defs/SaddleAxis.lean) `V` is the canonical unit vector
  $e$ spanning the unstable direction: if $k$ is the first index at which $\Pi_{kk}$ is
  maximal, then $e = \Pi\ e_k / \sqrt{\Pi_{kk}}$. Its largest coordinate in absolute value (the
  first one, if there are ties) is positive (a consequence of `saddleAxis_spec`).
- [`saddleLam`](EyringKramer/Frozen/Defs/SaddleLam.lean) `V` is $\lambda = -e^{\mathsf T} H_z e$.
  By [`saddleAxis_spec`](#saddleaxis_spec), $-\lambda \lt 0$ is the negative eigenvalue of
  $H_z$ and $e$ a unit eigenvector for it.
- [`saddleAbsHessian`](EyringKramer/Frozen/Defs/SaddleAbsHessian.lean) `V` is
  $S_z = H_z + 2\lambda\ e e^{\mathsf T} = |H_z|$, which is $\mathrm{diag}(\lambda, Q)$ in
  coordinates $(\sigma, y)$ along $e$ and $e^\perp$, where $Q$ is the restriction of $H_z$ to
  $e^\perp$.
- [`saddleI`](EyringKramer/Frozen/Defs/SaddleI.lean) `V ε` is
  $I_\varepsilon = \int_{\mathbb R} e^{-\lambda s^2/(2\varepsilon)}\ \mathrm ds$
  $\bigl(= \sqrt{2\pi\varepsilon/\lambda}\bigr)$.
- [`saddleZ`](EyringKramer/Frozen/Defs/SaddleZ.lean) `V ε` is
  $Z_\varepsilon = \int_{e^\perp} e^{-y^{\mathsf T}H_z y/(2\varepsilon)}\ \mathrm d\mathcal H^{d-1}(y)$
  $\bigl(= (2\pi\varepsilon)^{(d-1)/2}/\sqrt{\det Q}\bigr)$.
- [`saddleK`](EyringKramer/Frozen/Defs/SaddleK.lean) `V ε` is the capacity prefactor
  $K_\varepsilon = \varepsilon\ e^{-H/\varepsilon} Z_\varepsilon / I_\varepsilon$.
- [`ekTime`](EyringKramer/Frozen/Defs/EkTime.lean) `V ε` is the leading Eyring–Kramers time

  $$T_{\mathrm{EK}}(\varepsilon) = \frac{2\pi}{\lambda}\sqrt{\frac{|\det H_z|}{\det H_a}}\ e^{(H - U(m_a))/\varepsilon}.$$

The bracketed closed forms are elementary Gaussian integrals and are given only for
orientation; they are not part of the definitions. With them,
$K_\varepsilon = \frac{\lambda}{2\pi}(2\pi\varepsilon)^{d/2} e^{-H/\varepsilon}/\sqrt{|\det H_z|}$,
the classical leading capacity.

### The starting well

- [`MassBall V`](EyringKramer/Frozen/Defs/MassBall.lean) is a radius $r \gt 0$ (field `r`) such
  that the closed ball $\overline B(m_a, r)$ is contained in $\Omega_a$. We write
  $B_a = B(m_a, r)$.
- [`wellMass`](EyringKramer/Frozen/Defs/WellMass.lean) `Ba ε` is the local Gibbs mass
  $M_{a,\varepsilon} = \int_{B_a} e^{-U(x)/\varepsilon}\ \mathrm dx$ over the open ball.

### Polynomial calculus: jets, Gaussian means, correctors

- [`jet`](EyringKramer/Frozen/Defs/Jet.lean) `U hU x j` is the homogeneous Taylor polynomial
  $P_j^x(\xi) = \frac1{j!}D^jU(x)[\xi,\dots,\xi]$. At the saddle we write
  $P_j = P_j^z$, at the starting minimum $P_j^a = P_j^{m_a}$.
- [`gaussMean`](EyringKramer/Frozen/Defs/GaussMean.lean) `S hS q`: for a positive definite
  matrix $S$, $\mathbb E_S[q] = \int q\ \mathrm d\gamma_S$, where $\gamma_S$ is the centered
  Gaussian with covariance $S^{-1}$ (precision $S$).
- [`ouOperator`](EyringKramer/Frozen/Defs/OuOperator.lean) `lam S p` is
  $\mathcal A p = \lambda p - \mathcal L p$ with the Ornstein–Uhlenbeck operator
  $\mathcal L p = \Delta p - (S\xi)\cdot\nabla p$ acting on polynomials.
- [`CorrectorData d`](EyringKramer/Frozen/Defs/CorrectorData.lean) is abstract algebraic data
  $D = (\lambda, e, S, (P_j)_{j\in\mathbb N})$ (fields `lam`, `e`, `S`, `P`) with $\lambda \gt 0$,
  $|e| = 1$, $S$ positive definite and arbitrary polynomials $P_j$. No relation between them is
  assumed. Write $\sigma = e\cdot\xi$ and $\partial_e = e\cdot\nabla$.
- [`IsCorrectorSeq`](EyringKramer/Frozen/Defs/IsCorrectorSeq.lean) `D p`: the polynomials
  $(p_k)_{k\in\mathbb N}$ satisfy, for every $k \ge 1$, the corrector recursion

  $$\mathcal A p_k = -\partial_e P_{k+2} - \sum_{j=1}^{k-1}\Bigl[\nabla P_{j+2}\cdot\nabla p_{k-j} - \lambda\ \sigma\ (\partial_e P_{j+2})\ p_{k-j}\Bigr]$$

  ($p_0$ is unconstrained and never used).
- [`correctorField`](EyringKramer/Frozen/Defs/CorrectorField.lean) `D p k` is the vector
  polynomial $r_0 = e$, $r_k = \nabla p_k - \lambda\sigma p_k\ e$ for $k \ge 1$.
- [`saddleCorrectorData`](EyringKramer/Frozen/Defs/SaddleCorrectorData.lean) `V h` is the data
  $(\lambda, e, S_z, (P_j))$ of the saddle, given a proof `h` that $\lambda \gt 0$, $|e| = 1$
  and $S_z$ is positive definite. The theorems below assert these facts (as `∃ hS : …`) and
  then quantify over corrector sequences of this data; such sequences exist and are unique
  in degrees $k \ge 1$ ([`correctorSeq_existsUnique`](#correctorseq_existsunique)).
- [`weightPoly`](EyringKramer/Frozen/Defs/WeightPoly.lean) `P m` is the weight polynomial
  $w_m = [t^m]\exp\bigl(-\sum_{\ell=1}^m t^\ell P_{\ell+2}\bigr)$, a coefficient extraction in
  the formal power series ring over polynomials; $w_0 = 1$.
- [`capCoeff`](EyringKramer/Frozen/Defs/CapCoeff.lean) `D p hp n` is the capacity coefficient

  $$b_n = \mathbb E_S\Bigl[\sum_{k=0}^n\sum_{\ell=0}^n w_{2n-k-\ell}\ r_k\cdot r_\ell\Bigr].$$

  It does not depend on $p_0$. For the saddle data, $\mathbb E_{S_z}$ is the expectation under
  $\gamma_z = \mathcal N(0, S_z^{-1})$, which is $\mathcal N(0, \mathrm{diag}(\lambda, Q)^{-1})$ in the
  coordinates $(\sigma, y)$.
- [`massCoeff`](EyringKramer/Frozen/Defs/MassCoeff.lean) `S hS P n` is the mass coefficient
  $a_n = \mathbb E_S[w_{2n}]$, with $w$ built from $P$. It is used with $S = H_a$ and
  $P = (P_j^a)$.
- [`timeCoeff`](EyringKramer/Frozen/Defs/TimeCoeff.lean) `a b n` is defined for arbitrary real
  sequences by $c_0 = 1$ and $c_n = a_n - \sum_{j=1}^n b_j c_{n-j}$ for $n \ge 1$. With the
  mass and capacity coefficients ($a_0 = b_0 = 1$) these are the coefficients of the quotient
  $\sum a_n\varepsilon^n / \sum b_n\varepsilon^n$.
- [`derivTensor`](EyringKramer/Frozen/Defs/DerivTensor.lean) `U hU x n i` is the derivative
  tensor $D^nU(x)[e_{i_0},\dots,e_{i_{n-1}}]$ in the standard basis $(e_k)$ of $\mathbb R^d$.
- [`laplaceTerm`](EyringKramer/Frozen/Defs/LaplaceTerm.lean) `U hU x C` is the Laplace
  correction of $U$ at $x$ for a matrix $C$: with $T_{ijk} = D^3U(x)[e_i,e_j,e_k]$,
  $F_{ijkl} = D^4U(x)[e_i,e_j,e_k,e_l]$ and $t_k = \sum_{i,j}T_{ijk}C_{ij}$,

  $$G(x; C) = \frac18\sum_{k,l} t_kC_{kl}t_l + \frac1{12}\sum_{i,j,k,l,m,n}T_{ijk}T_{lmn}C_{il}C_{jm}C_{kn} - \frac18\sum_{i,j,k,l}F_{ijkl}C_{ij}C_{kl}.$$

  For positive definite $C$ this is $\mathbb E\bigl[\tfrac12P_3^2 - P_4\bigr]$ with
  $P_j^x$ in place of $P_j$, under the Gaussian $\mathcal N(0, C)$ (by Wick's theorem).

### The quartic double well

[`quarticPotential`](EyringKramer/Frozen/Defs/QuarticPotential.lean) is
$U(s, y) = \tfrac14(s^2 - 1)^2 + \tfrac12 y^2$ on $\mathbb R^2$.

## Main theorems

All theorems are in [`EyringKramer/Frozen/Thm/`](EyringKramer/Frozen/Thm), one per file. Unless
stated otherwise, $U$, $m_a$, $m_b$, $z$ satisfy the standing assumption, $A$, $B$ are terminals,
and all notation is that of the previous section. Each theorem is followed by its exact Lean
statement.

### Headline results

#### capacity_expansion

**Capacity expansion.** `EyringKramer.capacity_expansion`,
[EyringKramer/Frozen/Thm/CapacityExpansion.lean](EyringKramer/Frozen/Thm/CapacityExpansion.lean)

1. $\mathrm{ca}\mathrm p_\varepsilon(A,B) / K_\varepsilon = 1 + O(\varepsilon)$.
2. $\lambda \gt 0$, $|e| = 1$ and $S_z = H_z + 2\lambda ee^{\mathsf T}$ is positive definite, and
   for every corrector sequence $p$ of the saddle data: $b_0 = 1$, and for every
   $M \in \mathbb N$

   $$\frac{\mathrm{ca}\mathrm p_\varepsilon(A,B)}{K_\varepsilon} = \sum_{n=0}^M b_n\varepsilon^n + O(\varepsilon^{M+1}),$$

   where the constants depend on $U$, $A$, $B$, $M$ (and $p$).

<details><summary>Lean statement</summary>

```lean
theorem capacity_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal / saddleK V ε - 1| ≤ C * ε) ∧
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 0 = 1 ∧
        ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal / saddleK V ε -
              ∑ n ∈ Finset.range (M + 1),
                capCoeff (saddleCorrectorData V hS) p hp n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1)
```

</details>

#### meanTime_expansion

**Mean hitting time expansion.** `EyringKramer.meanTime_expansion`,
[EyringKramer/Frozen/Thm/MeanTimeExpansion.lean](EyringKramer/Frozen/Thm/MeanTimeExpansion.lean)

Let $K \subseteq \Omega_a$ be compact, let $B_a = B(m_a, r)$ be a mass ball, and let
$T_\varepsilon$ be the mean hitting time of $B$ for every $\varepsilon \in (0,1]$. Then, with all
estimates uniform in $x \in K$ (one pair $C$, $\varepsilon_0$ for all $x \in K$):

1. exact capacity formula: there are $C$, $c \gt 0$ and $\varepsilon_0 \gt 0$ with
   $$\Bigl|\frac{T_\varepsilon(x)\ \mathrm{ca}\mathrm p_\varepsilon(A,B)}{M_{a,\varepsilon}} - 1\Bigr| \le C e^{-c/\varepsilon} \qquad (\varepsilon \le \varepsilon_0,\ x \in K);$$
2. geometric formula:
   $$T_\varepsilon(x) = \frac{M_{a,\varepsilon}\ d_\varepsilon(A,B)}{\varepsilon\ e^{H/\varepsilon}\ V_\varepsilon(A,B)}\ \bigl(1 + O(\varepsilon)\bigr)$$
   in the precise form
   $$\Bigl|T_\varepsilon(x) \Big/ \Bigl(M_{a,\varepsilon} \Big/ \frac{\varepsilon e^{H/\varepsilon} V_\varepsilon(A,B)}{d_\varepsilon(A,B)}\Bigr) - 1\Bigr| \le C\varepsilon;$$
3. full expansion: $\lambda \gt 0$, $|e| = 1$, $S_z$ and $H_a$ are positive definite, and for every corrector sequence $p$
   of the saddle data and every $M \in \mathbb N$
   $$\frac{T_\varepsilon(x)}{T_{\mathrm{EK}}(\varepsilon)} = \sum_{n=0}^M c_n\varepsilon^n + O(\varepsilon^{M+1}),$$
   where $c_n$ = `timeCoeff a b n` with the mass coefficients $a_n = \mathbb E_{H_a}[w_{2n}(P^a)]$
   and the capacity coefficients $b_n$ of the saddle; $c_0 = 1$.

The constants depend on $U$, $A$, $B$, $K$, $r$, the family $T$ (and $M$, $p$) but not on
$x \in K$. No ordering of $U(m_a)$ and $U(m_b)$ is assumed.

<details><summary>Lean statement</summary>

```lean
theorem meanTime_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V)
    (Ba : MassBall V) {T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : ∀ ε, IsMeanHittingTime Tm ε (T ε)) :
    (∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤ C * Real.exp (-c / ε)) ∧
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x / (wellMass Ba ε /
            (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal)) -
          1| ≤ C * ε) ∧
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) (M : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / ekTime V ε -
              ∑ n ∈ Finset.range (M + 1),
                timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                    (jet V.U V.isEKPotential.smooth V.mA))
                  (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1)
```

</details>

#### geometric_capacity

**Geometric capacity formula.** `EyringKramer.geometric_capacity`,
[EyringKramer/Frozen/Thm/GeometricCapacity.lean](EyringKramer/Frozen/Thm/GeometricCapacity.lean)

$$
\frac{\mathrm{ca}\mathrm p_\varepsilon(A,B)}{\varepsilon\ e^{H/\varepsilon}\ V_\varepsilon(A,B)/d_\varepsilon(A,B)} = 1 + O(\varepsilon).
$$

<details><summary>Lean statement</summary>

```lean
theorem geometric_capacity {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal /
          (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal) - 1| ≤
        C * ε
```

</details>

#### geometry_estimate

**Weighted distance and separating area.** `EyringKramer.geometry_estimate`,
[EyringKramer/Frozen/Thm/GeometryEstimate.lean](EyringKramer/Frozen/Thm/GeometryEstimate.lean)

There are $C$ and $\varepsilon_0 \gt 0$ such that for all $\varepsilon \le \varepsilon_0$

$$
\Bigl|\frac{d_\varepsilon(A,B)}{e^{H/\varepsilon} I_\varepsilon} - 1\Bigr| \le C\varepsilon
\quad\text{and}\quad
\Bigl|\frac{V_\varepsilon(A,B)}{e^{-H/\varepsilon} Z_\varepsilon} - 1\Bigr| \le C\varepsilon.
$$

<details><summary>Lean statement</summary>

```lean
theorem geometry_estimate {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(weightedDist Tm ε).toReal / (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ C * ε ∧
      |(minCut Tm ε).toReal / (Real.exp (-V.U V.z / ε) * saddleZ V ε) - 1| ≤ C * ε
```

</details>

#### two_wells

**Two wells.** `EyringKramer.two_wells`,
[EyringKramer/Frozen/Thm/TwoWells.lean](EyringKramer/Frozen/Thm/TwoWells.lean)

$\lbrace U \lt H\rbrace = \Omega_a \cup \Omega_b$ with $\Omega_a \cap \Omega_b = \emptyset$, and
$H$ is the communication height
$H = \inf_\gamma \sup_{t\in[0,1]} U(\gamma(t))$ over continuous paths $\gamma$ from $m_a$ to
$m_b$ (Mathlib's `Path`).

<details><summary>Lean statement</summary>

```lean
theorem two_wells {d : ℕ} (V : EKPotential d) :
    {x | V.U x < V.U V.z} = wellA V ∪ wellB V ∧ Disjoint (wellA V) (wellB V) ∧
      V.U V.z = ⨅ γ : Path V.mA V.mB, ⨆ t, V.U (γ t)
```

</details>

#### sharpness

**Sharpness of the $O(\varepsilon)$ terms.** `EyringKramer.sharpness`,
[EyringKramer/Frozen/Thm/Sharpness.lean](EyringKramer/Frozen/Thm/Sharpness.lean)

There are a potential $U$ on $\mathbb R^2$ satisfying the standing assumption (with some
$m_a$, $m_b$, $z$) and constants $a, b, \alpha, c \gt 0$ such that:

- $U(m_a) = U(m_b) = 0$, $D^2U(m_a) = D^2U(m_b) = \mathrm{diag}(\alpha, b)$ and
  $H_z = \mathrm{diag}(-a, b)$;
- for some $\rho \gt 0$, $U$ is exactly quadratic near the minima:
  $U(x) = \tfrac12\bigl(\alpha(x_0 - m_0)^2 + b(x_1 - m_1)^2\bigr)$ for $x \in B(m, \rho)$,
  for both $m = (m_0, m_1) \in \lbrace m_a, m_b\rbrace$;
- there is $r_0 \gt 0$ such that for all terminals with $A \subseteq B(m_a, r_0)$ and
  $B \subseteq B(m_b, r_0)$:
  $$\frac{\mathrm{ca}\mathrm p_\varepsilon(A,B)}{\varepsilon\ e^{H/\varepsilon}\ V_\varepsilon(A,B)/d_\varepsilon(A,B)} = 1 - \frac{c}{ab}\varepsilon + O(\varepsilon^2),$$
  and for every family $T_\varepsilon$ of mean hitting times of $B$
  $$\frac{T_\varepsilon(m_a)}{\frac{2\pi}{\sqrt{a\alpha}}e^{H/\varepsilon}} = 1 + \frac{c}{ab}\varepsilon + O(\varepsilon^2) \quad\text{and}\quad \frac{T_\varepsilon(m_a)}{\frac{2\pi}{\sqrt{a\alpha}}e^{H/\varepsilon}} = 1 + \frac{c}{ab}\varepsilon + \frac{c^2(5a - 3b)}{2a^2b^2(a+b)}\varepsilon^2 + O(\varepsilon^3);$$
- $\lambda \gt 0$, $|e| = 1$, $S_z$ is positive definite and every corrector sequence of the saddle data has $p_1 = 0$,
  $p_2 = -\frac{c}{a+b}\ \sigma\ \bigl(\xi_1^2 + \frac1a\bigr)$ with $\sigma = e\cdot\xi$, and
  $b_2 = \frac{c^2(5b - 3a)}{2a^2b^2(a+b)}$.

Here $e = (1,0)$ by the sign convention of `saddleAxis` (so $\sigma = \xi_0$), $\lambda = a$ and $\frac{2\pi}{\sqrt{a\alpha}}e^{H/\varepsilon} = T_{\mathrm{EK}}(\varepsilon)$,
so both the geometric capacity formula and the leading Eyring–Kramers time have a nonzero
relative error of exact order $\varepsilon$. The theorem asserts the existence of such a
potential; it does not name a specific one.

<details><summary>Lean statement</summary>

```lean
theorem sharpness :
    ∃ (V : EKPotential 2) (a b α c : ℝ),
      0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < c ∧ V.U V.mA = 0 ∧ V.U V.mB = 0 ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mA = diagonal ![α, b] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mB = diagonal ![α, b] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.z = diagonal ![-a, b] ∧
      (∃ ρ > 0, (∀ x ∈ Metric.ball V.mA ρ,
          V.U x = (α * (x 0 - V.mA 0) ^ 2 + b * (x 1 - V.mA 1) ^ 2) / 2) ∧
        ∀ x ∈ Metric.ball V.mB ρ,
          V.U x = (α * (x 0 - V.mB 0) ^ 2 + b * (x 1 - V.mB 1) ^ 2) / 2) ∧
      (∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ → Tm.B ⊆ Metric.ball V.mB r₀ →
        (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal /
              (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal) -
            (1 - c / (a * b) * ε)| ≤ C * (ε : ℝ) ^ 2) ∧
        ∀ T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
          (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (2 * Real.pi / Real.sqrt (a * α) * Real.exp (V.U V.z / ε)) -
                (1 + c / (a * b) * ε)| ≤ C * (ε : ℝ) ^ 2) ∧
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (2 * Real.pi / Real.sqrt (a * α) * Real.exp (V.U V.z / ε)) -
                (1 + c / (a * b) * ε +
                  c ^ 2 * (5 * a - 3 * b) / (2 * a ^ 2 * b ^ 2 * (a + b)) * (ε : ℝ) ^ 2)| ≤
              C * (ε : ℝ) ^ 3) ∧
      ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          p 1 = 0 ∧
          p 2 = -(C (c / (a + b)) * (∑ i, C (saddleAxis V i) * X i) * (X 1 ^ 2 + C (1 / a))) ∧
          capCoeff (saddleCorrectorData V hS) p hp 2 =
            c ^ 2 * (5 * b - 3 * a) / (2 * a ^ 2 * b ^ 2 * (a + b))
```

</details>

#### quartic_meanTime

**The quartic double well.** `EyringKramer.quartic_meanTime`,
[EyringKramer/Frozen/Thm/QuarticMeanTime.lean](EyringKramer/Frozen/Thm/QuarticMeanTime.lean)

$U(s,y) = \tfrac14(s^2-1)^2 + \tfrac12y^2$ satisfies the standing assumption with
$m_a = (-1, 0)$, $m_b = (1, 0)$ and $z = 0$, and there is $r_0 \gt 0$ such that for all terminals
with $A \subseteq B(m_a, r_0)$, $B \subseteq B(m_b, r_0)$ and every family $T_\varepsilon$ of
mean hitting times of $B$

$$
\frac{T_\varepsilon(m_a)}{\sqrt2\ \pi\ e^{1/(4\varepsilon)}} = 1 + \frac32\varepsilon + \frac{57}8\varepsilon^2 + O(\varepsilon^3).
$$

<details><summary>Lean statement</summary>

```lean
theorem quartic_meanTime :
    ∃ V : EKPotential 2, V.U = quarticPotential ∧ V.mA = !₂[-1, 0] ∧ V.mB = !₂[1, 0] ∧
      V.z = 0 ∧
      ∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ → Tm.B ⊆ Metric.ball V.mB r₀ →
        ∀ T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (Real.sqrt 2 * Real.pi * Real.exp (1 / (4 * ε))) -
                (1 + 3 / 2 * ε + 57 / 8 * (ε : ℝ) ^ 2)| ≤ C * (ε : ℝ) ^ 3
```

</details>

#### quartic_divergence

**Divergence of the quartic prefactor series.** `EyringKramer.quartic_divergence`,
[EyringKramer/Frozen/Thm/QuarticDivergence.lean](EyringKramer/Frozen/Thm/QuarticDivergence.lean)

Let $U$ be the quartic double well with $m_a = (-1, 0)$ (as part of any `EKPotential 2`). Then
$\lambda \gt 0$, $|e| = 1$, $S_z$ and $H_a$ are positive definite, and for every corrector
sequence of the saddle data the
mean-time coefficients are

$$
c_n = \sum_{k=0}^n j_k\ j_{n-k},\qquad j_n = \frac{(4n)!}{16^n\ (2n)!\ n!},
$$

and for every real $x \ne 0$ the series $\sum_n c_n x^n$ is not summable. In particular the
expansion of `meanTime_expansion` has radius of convergence zero for this potential.

<details><summary>Lean statement</summary>

```lean
theorem quartic_divergence (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        (∀ n, timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n =
          ∑ k ∈ Finset.range (n + 1),
            ((4 * k).factorial / (16 ^ k * (2 * k).factorial * k.factorial) : ℝ) *
              ((4 * (n - k)).factorial /
                (16 ^ (n - k) * (2 * (n - k)).factorial * (n - k).factorial) : ℝ)) ∧
        ∀ x : ℝ, x ≠ 0 → ¬ Summable fun n =>
          timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n *
            x ^ n
```

</details>

### Explicit coefficients

#### capCoeff_one

**The first capacity coefficient.** `EyringKramer.capCoeff_one`,
[EyringKramer/Frozen/Thm/CapCoeffOne.lean](EyringKramer/Frozen/Thm/CapCoeffOne.lean)

$\lambda \gt 0$, $|e| = 1$, $S_z$ is positive definite and for every corrector sequence $p$ of
the saddle data

$$
b_1 = \mathbb E_{S_z}\bigl[\tfrac12P_3^2 - P_4\bigr] - \mathbb E_{S_z}\bigl[(\partial_eP_3)(-p_1)\bigr],
$$

where $-p_1 = \mathcal A^{-1}\partial_eP_3$ by the corrector recursion.

<details><summary>Lean statement</summary>

```lean
theorem capCoeff_one {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 1 =
          gaussMean (saddleAbsHessian V) hS.2.2
              (C (1 / 2) * jet V.U V.isEKPotential.smooth V.z 3 ^ 2 -
                jet V.U V.isEKPotential.smooth V.z 4) -
            gaussMean (saddleAbsHessian V) hS.2.2
              ((∑ i, C (saddleAxis V i) * pderiv i (jet V.U V.isEKPotential.smooth V.z 3)) *
                -p 1)
```

</details>

#### capCoeff_two

**The second capacity coefficient.** `EyringKramer.capCoeff_two`,
[EyringKramer/Frozen/Thm/CapCoeffTwo.lean](EyringKramer/Frozen/Thm/CapCoeffTwo.lean)

For arbitrary corrector data $D$ and every corrector sequence $p$ of $D$, with
$(r)_e = e\cdot r$,

$$
b_2 = \mathbb E_S\Bigl[w_4 + 2w_3(r_1)_e + w_2\bigl(|r_1|^2 + 2(r_2)_e\bigr) + 2w_1\ r_1\cdot r_2 + |r_2|^2\Bigr].
$$

<details><summary>Lean statement</summary>

```lean
theorem capCoeff_two {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq D p) :
    capCoeff D p hp 2 =
      gaussMean D.S D.posDef
        (weightPoly D.P 4 +
          2 * weightPoly D.P 3 * (∑ i, C (D.e i) * correctorField D p 1 i) +
          weightPoly D.P 2 * ((∑ i, correctorField D p 1 i ^ 2) +
            2 * ∑ i, C (D.e i) * correctorField D p 2 i) +
          2 * weightPoly D.P 1 * (∑ i, correctorField D p 1 i * correctorField D p 2 i) +
          ∑ i, correctorField D p 2 i ^ 2)
```

</details>

#### capCoeff_inverse

**Inverse formula for the corrector term.** `EyringKramer.capCoeff_inverse`,
[EyringKramer/Frozen/Thm/CapCoeffInverse.lean](EyringKramer/Frozen/Thm/CapCoeffInverse.lean)

Let $D$ be arbitrary corrector data, $p$ a corrector sequence, $(v_i)$ an orthonormal basis of
$\mathbb R^d$ with $Sv_i = \nu_iv_i$, and $\zeta_i = v_i\cdot\xi$. If

$$
\partial_eP_3 = s_0 + \sum_i a_i\bigl(\zeta_i^2 - \nu_i^{-1}\bigr) + \sum_{i \lt j} a_{ij}\ \zeta_i\zeta_j,
$$

then

$$
\mathbb E_S\bigl[(\partial_eP_3)(-p_1)\bigr] = \frac{s_0^2}{\lambda} + \sum_i\frac{2a_i^2}{\nu_i^2(\lambda + 2\nu_i)} + \sum_{i \lt j}\frac{a_{ij}^2}{\nu_i\nu_j(\lambda + \nu_i + \nu_j)}.
$$

<details><summary>Lean statement</summary>

```lean
theorem capCoeff_inverse {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq D p) (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s₀ : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hdecomp : ∑ i, C (D.e i) * pderiv i (D.P 3) =
      C s₀ + ∑ i, C (a i) * ((∑ k, C (v i k) * X k) ^ 2 - C (ν i)⁻¹) +
        ∑ i, ∑ j, if i < j then
          C (b i j) * (∑ k, C (v i k) * X k) * (∑ k, C (v j k) * X k) else 0) :
    gaussMean D.S D.posDef ((∑ i, C (D.e i) * pderiv i (D.P 3)) * -p 1) =
      s₀ ^ 2 / D.lam + ∑ i, 2 * a i ^ 2 / (ν i ^ 2 * (D.lam + 2 * ν i)) +
        ∑ i, ∑ j, if i < j then b i j ^ 2 / (ν i * ν j * (D.lam + ν i + ν j)) else 0
```

</details>

#### capCoeff_one_example

**The first correction can change sign.** `EyringKramer.capCoeff_one_example`,
[EyringKramer/Frozen/Thm/CapCoeffOneExample.lean](EyringKramer/Frozen/Thm/CapCoeffOneExample.lean)

Let $D$ be corrector data in $d = 2$ with $\lambda = 1$, $e = (1, 0)$, $S = I$,
$P_3 = \beta\ \xi_0\xi_1^2$ and $P_4 = 0$ (other $P_j$ arbitrary). Then a corrector sequence
exists, and every corrector sequence satisfies $p_1 = -\frac\beta3(\xi_1^2 + 2)$,
$\mathbb E_S[\tfrac12P_3^2] = \tfrac32\beta^2$,
$\mathbb E_S[(\partial_0P_3)(-p_1)] = \tfrac53\beta^2$ and $b_1 = -\beta^2/6$. Omitting the
corrector term would give $b_1 = \tfrac32\beta^2$ (of the opposite sign when $\beta \ne 0$).

<details><summary>Lean statement</summary>

```lean
theorem capCoeff_one_example (D : CorrectorData 2) (β : ℝ) (hlam : D.lam = 1)
    (he : D.e = EuclideanSpace.single 0 1) (hS : D.S = 1) (hP3 : D.P 3 = C β * X 0 * X 1 ^ 2)
    (hP4 : D.P 4 = 0) :
    (∃ p, IsCorrectorSeq D p) ∧
      ∀ p (hp : IsCorrectorSeq D p),
        p 1 = -(C (β / 3) * (X 1 ^ 2 + 2)) ∧
        gaussMean D.S D.posDef (C (1 / 2) * D.P 3 ^ 2) = 3 / 2 * β ^ 2 ∧
        gaussMean D.S D.posDef (pderiv 0 (D.P 3) * -p 1) = 5 / 3 * β ^ 2 ∧
        capCoeff D p hp 1 = -β ^ 2 / 6
```

</details>

#### weightPoly_explicit

**The first weight polynomials.** `EyringKramer.weightPoly_explicit`,
[EyringKramer/Frozen/Thm/WeightPolyExplicit.lean](EyringKramer/Frozen/Thm/WeightPolyExplicit.lean)

For every family of polynomials $(P_j)$: $w_0 = 1$, $w_1 = -P_3$,
$w_2 = \tfrac12P_3^2 - P_4$, $w_3 = -P_5 + P_3P_4 - \tfrac16P_3^3$ and
$w_4 = -P_6 + P_3P_5 + \tfrac12P_4^2 - \tfrac12P_3^2P_4 + \tfrac1{24}P_3^4$.

<details><summary>Lean statement</summary>

```lean
theorem weightPoly_explicit {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) :
    weightPoly P 0 = 1 ∧ weightPoly P 1 = -P 3 ∧
    weightPoly P 2 = C (1 / 2) * P 3 ^ 2 - P 4 ∧
    weightPoly P 3 = -P 5 + P 3 * P 4 - C (1 / 6) * P 3 ^ 3 ∧
    weightPoly P 4 = -P 6 + P 3 * P 5 + C (1 / 2) * P 4 ^ 2 - C (1 / 2) * P 3 ^ 2 * P 4 +
      C (1 / 24) * P 3 ^ 4
```

</details>

#### massCoeff_explicit

**The first mass coefficients.** `EyringKramer.massCoeff_explicit`,
[EyringKramer/Frozen/Thm/MassCoeffExplicit.lean](EyringKramer/Frozen/Thm/MassCoeffExplicit.lean)

For every positive definite $S$ and every family $(P_j)$:
$a_1 = \mathbb E_S\bigl[\tfrac12P_3^2 - P_4\bigr]$ and $a_2 = \mathbb E_S[w_4]$.

<details><summary>Lean statement</summary>

```lean
theorem massCoeff_explicit {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) :
    massCoeff S hS P 1 = gaussMean S hS (C (1 / 2) * P 3 ^ 2 - P 4) ∧
      massCoeff S hS P 2 = gaussMean S hS (weightPoly P 4)
```

</details>

#### timeCoeff_explicit

**The first mean-time coefficients.** `EyringKramer.timeCoeff_explicit`,
[EyringKramer/Frozen/Thm/TimeCoeffExplicit.lean](EyringKramer/Frozen/Thm/TimeCoeffExplicit.lean)

For arbitrary real sequences $a$, $b$: $c_1 = a_1 - b_1$ and
$c_2 = a_2 - b_2 + b_1^2 - a_1b_1$.

<details><summary>Lean statement</summary>

```lean
theorem timeCoeff_explicit (a b : ℕ → ℝ) :
    timeCoeff a b 1 = a 1 - b 1 ∧
      timeCoeff a b 2 = a 2 - b 2 + b 1 ^ 2 - a 1 * b 1
```

</details>

#### capCoeff_jetDependence

**$b_n$ depends only on a finite jet at the saddle.** `EyringKramer.capCoeff_jetDependence`,
[EyringKramer/Frozen/Thm/CapCoeffJetDependence.lean](EyringKramer/Frozen/Thm/CapCoeffJetDependence.lean)

Let $U$ and $U'$ be two potentials on the same $\mathbb R^d$ satisfying the standing assumption,
with saddles $z$ and $z'$, and let $n \in \mathbb N$. If $P_j^z(U) = P_j^{z'}(U')$ for all
$j \le 2n+2$, then both saddle data satisfy $\lambda \gt 0$, $|e| = 1$, $S_z$ positive definite,
and $b_n(U, p) = b_n(U', p')$ for all corrector sequences $p$ of $U$ and $p'$ of $U'$.

<details><summary>Lean statement</summary>

```lean
theorem capCoeff_jetDependence {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjet : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef)),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        capCoeff (saddleCorrectorData V hS) p hp n =
          capCoeff (saddleCorrectorData V' hS') p' hp' n
```

</details>

#### timeCoeff_jetDependence

**$c_n$ depends only on finite jets at the saddle and the starting minimum.**
`EyringKramer.timeCoeff_jetDependence`,
[EyringKramer/Frozen/Thm/TimeCoeffJetDependence.lean](EyringKramer/Frozen/Thm/TimeCoeffJetDependence.lean)

With $U$, $U'$, $n$ as above, if moreover $P_j^{m_a}(U) = P_j^{m_a'}(U')$ for all $j \le 2n+2$,
then $\lambda \gt 0$, $|e| = 1$ for both saddle data, $S_z$, $S_{z'}$, $H_a$ and $H_a'$ are
positive definite, and the mean-time coefficients
$c_n$ of $U$ and $U'$ (built from any corrector sequences $p$, $p'$) are equal.

<details><summary>Lean statement</summary>

```lean
theorem timeCoeff_jetDependence {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjet : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j)
    (hjetA : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.mA j = jet V'.U V'.isEKPotential.smooth V'.mA j) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef)
      (hHa' : (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n =
          timeCoeff (massCoeff (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA) hHa'
            (jet V'.U V'.isEKPotential.smooth V'.mA))
            (capCoeff (saddleCorrectorData V' hS') p' hp') n
```

</details>

### Coefficients in derivatives of the potential

The first-order coefficients written directly in the derivatives of $U$. Let $v_1,\dots,v_d$ be
an orthonormal eigenbasis of $S_z$ with eigenvalues $\nu_1,\dots,\nu_d \gt 0$ (one exists, and
the formulas below hold for every choice), and set

$$M_{ij} = \tfrac12 D^3U(z)[e, v_i, v_j], \qquad s_0 = \sum_i \frac{M_{ii}}{\nu_i},$$

$$R = \frac{s_0^2}{\lambda} + \sum_i \frac{2M_{ii}^2}{\nu_i^2(\lambda + 2\nu_i)} + \sum_{i \lt j}\frac{4M_{ij}^2}{\nu_i\nu_j(\lambda + \nu_i + \nu_j)}.$$

(Since $\lambda$ and all $\nu_i$ are positive, $R \ge 0$.)

The term $R$ comes from the first corrector $p_1$, the solution of
$\mathcal A p_1 = -\partial_e P_3$.

#### massCoeff_one_eq_laplaceTerm

**$a_1$ in derivatives.** `EyringKramer.massCoeff_one_eq_laplaceTerm`,
[EyringKramer/Frozen/Thm/MassCoeffOneDerivatives.lean](EyringKramer/Frozen/Thm/MassCoeffOneDerivatives.lean)

$H_a$ is positive definite and $a_1 = G(m_a; H_a^{-1})$.

<details><summary>Lean statement</summary>

```lean
theorem massCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef,
      massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
          (jet V.U V.isEKPotential.smooth V.mA) 1 =
        laplaceTerm V.U V.isEKPotential.smooth V.mA
          (hessianMatrix V.U V.isEKPotential.smooth V.mA)⁻¹
```

</details>

#### capCoeff_one_eq_laplaceTerm

**$b_1$ in derivatives.** `EyringKramer.capCoeff_one_eq_laplaceTerm`,
[EyringKramer/Frozen/Thm/CapCoeffOneDerivatives.lean](EyringKramer/Frozen/Thm/CapCoeffOneDerivatives.lean)

$\lambda \gt 0$, $|e| = 1$, $S_z$ is positive definite, an orthonormal eigenbasis of $S_z$
exists, and for every such eigenbasis and every corrector sequence $p$,

$$b_1 = G(z; S_z^{-1}) - R.$$

<details><summary>Lean statement</summary>

```lean
theorem capCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          ∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        (∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 V.U V.z ![saddleAxis V, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          capCoeff (saddleCorrectorData V hS) p hp 1 =
            laplaceTerm V.U V.isEKPotential.smooth V.z (saddleAbsHessian V)⁻¹ -
              (s₀ ^ 2 / saddleLam V +
                ∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (saddleLam V + 2 * ν i)) +
                ∑ i, ∑ j, if i < j then
                  4 * M i j ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) else 0)
```

</details>

#### timeCoeff_one_eq_laplaceTerm

**$c_1$ in derivatives.** `EyringKramer.timeCoeff_one_eq_laplaceTerm`,
[EyringKramer/Frozen/Thm/TimeCoeffOneDerivatives.lean](EyringKramer/Frozen/Thm/TimeCoeffOneDerivatives.lean)

With the same positivity facts and $H_a$ positive definite, for every orthonormal eigenbasis of $S_z$ and every corrector
sequence $p$, the first-order coefficient of the mean hitting time
$T_\varepsilon(x) = T_{\mathrm{EK}}(\varepsilon)\bigl(1 + c_1\varepsilon + O(\varepsilon^2)\bigr)$
([`meanTime_expansion`](#meantime_expansion)) is

$$c_1 = G(m_a; H_a^{-1}) - G(z; S_z^{-1}) + R.$$

For the quartic double well a direct computation gives $G(m_a; H_a^{-1}) = \tfrac34$,
$G(z; S_z^{-1}) = -\tfrac34$ and $R = 0$, so $c_1 = \tfrac32$, in agreement with
[`quartic_meanTime`](#quartic_meantime).

<details><summary>Lean statement</summary>

```lean
theorem timeCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          ∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        (∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 V.U V.z ![saddleAxis V, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          timeCoeff
              (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                (jet V.U V.isEKPotential.smooth V.mA))
              (capCoeff (saddleCorrectorData V hS) p hp) 1 =
            laplaceTerm V.U V.isEKPotential.smooth V.mA
                (hessianMatrix V.U V.isEKPotential.smooth V.mA)⁻¹ -
              laplaceTerm V.U V.isEKPotential.smooth V.z (saddleAbsHessian V)⁻¹ +
              (s₀ ^ 2 / saddleLam V +
                ∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (saddleLam V + 2 * ν i)) +
                ∑ i, ∑ j, if i < j then
                  4 * M i j ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) else 0)
```

</details>

### Existence, uniqueness and saddle data

#### correctorSeq_existsUnique

**Corrector sequence.** `EyringKramer.correctorSeq_existsUnique`,
[EyringKramer/Frozen/Thm/CorrectorSeqExistsUnique.lean](EyringKramer/Frozen/Thm/CorrectorSeqExistsUnique.lean)

$\lambda \gt 0$, $|e| = 1$ and $S_z$ is positive definite; the saddle data admit a corrector
sequence $p$, every corrector sequence $q$ satisfies $q_k = p_k$ for all $k \ge 1$, and every
corrector sequence has parity $p_k(-\xi) = (-1)^{k+1}p_k(\xi)$ for $k \ge 1$.

<details><summary>Lean statement</summary>

```lean
theorem correctorSeq_existsUnique {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      (∃ p, IsCorrectorSeq (saddleCorrectorData V hS) p ∧
        ∀ q, IsCorrectorSeq (saddleCorrectorData V hS) q → ∀ k, 1 ≤ k → q k = p k) ∧
      ∀ p, IsCorrectorSeq (saddleCorrectorData V hS) p →
        ∀ k, 1 ≤ k → ∀ ξ : Fin d → ℝ, eval (-ξ) (p k) = (-1) ^ (k + 1) * eval ξ (p k)
```

</details>

#### meanHittingTime_existsUnique

**Mean hitting time.** `EyringKramer.meanHittingTime_existsUnique`,
[EyringKramer/Frozen/Thm/MeanHittingTimeExistsUnique.lean](EyringKramer/Frozen/Thm/MeanHittingTimeExistsUnique.lean)

For every $\varepsilon \in (0,1]$ there is exactly one $T$ with `IsMeanHittingTime Tm ε T`,
i.e. exactly one minimal nonnegative classical solution of $-\mathcal L_\varepsilon T = 1$ on
$\mathbb R^d \setminus B$, $T = 0$ on $B$.

<details><summary>Lean statement</summary>

```lean
theorem meanHittingTime_existsUnique {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : ∃! T, IsMeanHittingTime Tm ε T
```

</details>

#### saddleAxis_spec

**The canonical saddle data.** `EyringKramer.saddleAxis_spec`,
[EyringKramer/Frozen/Thm/SaddleAxisSpec.lean](EyringKramer/Frozen/Thm/SaddleAxisSpec.lean)

$\lambda \gt 0$; $|e| = 1$; $H_ze = -\lambda e$; the negative roots of the characteristic
polynomial of $H_z$, as a multiset, are exactly $\lbrace -\lambda\rbrace$; every unit vector $v$
with $H_zv = -\lambda v$ equals $e$ or $-e$; and $\Pi = ee^{\mathsf T}$.

<details><summary>Lean statement</summary>

```lean
theorem saddleAxis_spec {d : ℕ} (V : EKPotential d) :
    0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧
    hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V) =
      (-saddleLam V) • WithLp.ofLp (saddleAxis V) ∧
    (hessianMatrix V.U V.isEKPotential.smooth V.z).charpoly.roots.filter (fun r => r < 0) =
      {-saddleLam V} ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp v =
        (-saddleLam V) • WithLp.ofLp v → v = saddleAxis V ∨ v = -saddleAxis V) ∧
    saddleProj V = vecMulVec (WithLp.ofLp (saddleAxis V)) (WithLp.ofLp (saddleAxis V))
```

</details>

## Verification

### What is checked

- **Statements.** Every definition and main theorem lives in its own file under
  [`EyringKramer/Frozen/`](EyringKramer/Frozen) (41 definitions in `Defs/`, 23 theorems in
  `Thm/`, exactly one declaration per file). [`formalization/manifest.json`](formalization/manifest.json)
  records SHA-256 hashes of each definition file and, for each theorem file, of all bytes before
  and after the proof body, together with the files of the definitions it uses. Each theorem's
  proof body is the one-line `by exact EyringKramer.Provider.<name> …`; the actual proofs are in
  the rest of the library. A reader who has checked the statements in `Frozen/` (and the
  definitions they use) need not read anything else to know what is proved.
- **Proofs.** All 23 theorems are proved without `sorry`, and each depends only on the axioms
  `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel.** The guard suite recompiles the project and replays every module's environment in
  the Lean kernel.

### Requirements

- [elan](https://github.com/leanprover/elan) with the toolchain pinned in
  [`lean-toolchain`](lean-toolchain): `leanprover/lean4:v4.37.0-rc1`.
- Dependencies, pinned in [`lake-manifest.json`](lake-manifest.json) (also recorded in
  [`formalization/environment.json`](formalization/environment.json)):
  - Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
    ([leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4));
  - Tau Ceti `1fb0789b2d6f20cffded6f99a9f4739c45dbb791`
    ([TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti)), which pins the same
    toolchain and Mathlib commit;
  - the transitive Mathlib dependencies (batteries, aesop, Qq, ProofWidgets, plausible,
    LeanSearchClient, import-graph, Cli) at the commits listed in the manifest.
- Python 3.10 or newer for the checking scripts.
- A machine with several cores and about 5 GB of free memory (peak usage). After the
  dependencies are built, a full build of the project takes about 4 minutes on a many-core
  machine, and the full guard suite about 40 minutes.

### Build

```sh
git clone https://github.com/BennyAvelin/EyringKramersFormal.git
cd EyringKramersFormal
lake exe cache get   # download prebuilt Mathlib artifacts
lake build           # builds the needed Tau Ceti modules from source, then the library
```

Tau Ceti has no artifact cache; the first `lake build` compiles the Tau Ceti modules the library
imports (several hundred files) before the project itself.

### Axioms

For each main theorem, a file such as

```lean
import EyringKramer.Frozen.Thm.CapacityExpansion

#print axioms EyringKramer.capacity_expansion
```

run with `lake env lean Axioms.lean` prints

```text
'EyringKramer.capacity_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check all 23 theorems, one Lean process per theorem (this is what CI runs):

```sh
bash scripts/check_axioms.sh
```

It prints the axioms of each theorem and ends with `AXIOMS OK` only if every theorem depends on
exactly these three axioms. (Importing all 23 theorem modules into a single Lean process maps
every `.olean` of the dependency closure into memory and can exceed the default Linux limit
`vm.max_map_count`; one process per theorem avoids this.)

### Frozen statements

```sh
python3 scripts/check_frozen_anchors.py --root . --manifest formalization/manifest.json
```

prints `FROZEN-ANCHOR GUARD OK` when every file in `EyringKramer/Frozen/` matches its recorded
hashes, contains exactly one declaration with the recorded name, and every theorem body is the
one-line delegation to its implementation (`EyringKramer.Provider.<name>`).

### Guard suite and kernel replay

```sh
scripts/guards/run_all.sh --all
```

Run it after `lake build` (it reads the compiled dependencies but never builds them). It exits
with status zero and prints `LANDING-GUARDS OK` only if all of the following pass
(details in [`scripts/guards/README.md`](scripts/guards/README.md)):

1. the frozen-statement check above;
2. module-header, visibility and line-length checks on every Lean file;
3. a source lint rejecting `sorry`, `admit`, `axiom`/`constant` declarations, `sorryAx`,
   `native_decide`, custom elaborators, macros and syntax extensions, `run_*` commands and
   `debug.*` options;
4. an import-isolation check of every module's project import closure;
5. a fresh project-only compile of every module, invoking the pinned `lean` executable directly
   into a temporary directory (no Lake, no reused project artifacts), followed by a kernel
   replay (`Lean.Kernel.Environment.replay`) of each module's exact compiled constants,
   including private proofs, against its imports;
6. a mutation suite of negative controls (planted violations in a disposable copy, including a
   forged proof of `False` that the kernel must reject) confirming that each check fails when it
   should.

Mathlib and Tau Ceti are the trust boundary: their compiled artifacts are used as built by Lake
and are not replayed by this suite.

## Repository layout

| Directory | Contents |
| --- | --- |
| [`EyringKramer/Frozen/`](EyringKramer/Frozen) | The 41 definitions (`Defs/`) and 23 main theorem statements (`Thm/`), one per file |
| [`EyringKramer/Provider/`](EyringKramer/Provider) | One module per main theorem, proving it from the rest of the library |
| [`EyringKramer/Foundations/`](EyringKramer/Foundations) | Gibbs measure, generator, weak gradients, weighted Sobolev spaces, saddle coordinates |
| [`EyringKramer/Setting/`](EyringKramer/Setting) | Consequences of the assumptions: saddle spectrum and Taylor expansions, smooth domains, boundary traces |
| [`EyringKramer/Passage/`](EyringKramer/Passage) | Topology of the wells, descending flow, saddle passage, separating surfaces |
| [`EyringKramer/GaussianIntegration/`](EyringKramer/GaussianIntegration) | Laplace-type Gaussian estimates with signed cubic remainders |
| [`EyringKramer/Geometry/`](EyringKramer/Geometry) | Weighted distance and separating area estimates, geometric capacity formula |
| [`EyringKramer/Poisson/`](EyringKramer/Poisson) | Weighted Dirichlet and Poisson problems, regularity, Gauss–Green formulas, mean hitting time |
| [`EyringKramer/Capacity/`](EyringKramer/Capacity) | Trial functions, unit flows and Thomson's principle; the relative $O(\varepsilon)$ capacity estimate |
| [`EyringKramer/Correctors/`](EyringKramer/Correctors) | Polynomial corrector calculus (`Algebra/`) and the global corrector and capacity expansion (`Analysis/`) |
| [`EyringKramer/Localization/`](EyringKramer/Localization) | Gibbs localization in the starting well, killed semigroup, Poincaré estimates, relative flatness |
| [`EyringKramer/Time/`](EyringKramer/Time) | Mean hitting time: capacity quotient, Laplace expansion of the well mass, time coefficients |
| [`EyringKramer/Coefficients/`](EyringKramer/Coefficients) | Explicit weight polynomials and first two coefficients, inverse formula, sign-change example |
| [`EyringKramer/Examples/`](EyringKramer/Examples) | The sharpness example (`Sharpness/`) and the quartic double well (`Quartic/`) |
| [`EyringKramer/Lib/`](EyringKramer/Lib) | General-purpose lemmas (calculus, Gaussians, geometry, linear algebra, measure theory, ODE, Sobolev, topology) |
| [`formalization/`](formalization) | `manifest.json` (statement hashes) and `environment.json` (pinned environment) |
| [`scripts/`](scripts) | `check_frozen_anchors.py` and the guard suite `guards/` |

## Dependencies and attribution

- [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0).
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache 2.0). The following files are
  copyright, wholly or in part, the Tau Ceti contributors, as stated in their headers:
  `EyringKramer/Lib/Sobolev/ChartChainRule.lean`, `EyringKramer/Lib/Sobolev/ChartJacobian.lean`,
  `EyringKramer/Lib/Sobolev/Pullback.lean`, `EyringKramer/Lib/ODE/SmoothFlow.lean`,
  `EyringKramer/Poisson/Sobolev.lean`, `EyringKramer/Localization/EulerApproximation.lean`,
  `EyringKramer/Localization/WeakEstimates.lean`, `EyringKramer/Setting/NormalSliceEmbedding.lean`.
- [`scripts/guards/KernelReplay.lean`](scripts/guards/KernelReplay.lean) adapts
  `LeanChecker.replayFromImports` from Lean 4 (Kim Morrison, Sebastian Ullrich; Apache 2.0); see
  [`scripts/guards/NOTICE`](scripts/guards/NOTICE) and [`scripts/guards/LICENSE`](scripts/guards/LICENSE).

## License

Apache 2.0; see [LICENSE](LICENSE).
