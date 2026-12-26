# EyringKramersFormal

[![Build][build-badge]][build-workflow]
[![Kernel replay][kernel-replay-badge]][kernel-replay-workflow]
[![Palomar Comparator][comparator-badge]][comparator-workflow]

[build-badge]:
  https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/build.yml/badge.svg
[build-workflow]: https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/build.yml
[kernel-replay-badge]:
  https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/kernel-replay.yml/badge.svg
[kernel-replay-workflow]:
  https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/kernel-replay.yml
[comparator-badge]:
  https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/palomar-comparator.yml/badge.svg
[comparator-workflow]:
  https://github.com/BennyAvelin/EyringKramersFormal/actions/workflows/palomar-comparator.yml

A Lean 4 / Mathlib formalization of sharp Eyring–Kramers asymptotics for the reversible diffusion
$\mathrm dX_t = -\nabla U(X_t)\ \mathrm dt + \sqrt{2\varepsilon}\ \mathrm dW_t$ on $\mathbb R^d$,
$d \ge 2$, with a smooth confining potential $U$ that has two nondegenerate minima and one
index-one saddle. The library proves full asymptotic expansions, to every finite order in the
noise $\varepsilon$, of the capacity between the two wells and of the mean hitting time of a
fixed terminal in the second well, uniformly for starting points in compact subsets of the
first well. It also proves a relative $O(\varepsilon)$ geometric capacity formula (weighted
distance and separating area), explicit formulas for the first coefficients
(the first-order coefficients also in terms of the
third and fourth derivatives of $U$), a two-dimensional example showing that the
$O(\varepsilon)$ error terms are sharp, and a quartic double-well example whose prefactor series
diverges. A second part treats Morse potentials with many wells whose relevant saddles all have
the same height: it proves all-orders expansions of the local saddle conductances and of the
cluster masses, an exponentially accurate network formula for the
mean hitting time of the union of small balls around the minima in a set of target wells, the
resulting all-orders expansion with an explicit first correction, and the two-cluster case.
The mean hitting time is characterized analytically through the Poisson equation of the generator.
The stochastic process itself is not formalized.
A third part compares the slow min–max values of the multiwell Dirichlet form to a grounded
network pencil, counts them and estimates the gap, and gives all-orders expansions of the scaled
slow min–max values whose corresponding leading reduced-pencil roots are simple. For a single
slow cluster it relates the first min–max value to the reciprocal mean hitting time.
A fourth part treats the hierarchy of separating saddle heights. It compares Dirichlet min–max
values to a pool of merger pencils, derives all-orders expansions for the scaled positive values
in that pool's range, and gives the effect of pinning deeper minima, including ties.
All 45 theorem statements are proved.
Each of them depends only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`, and the kernel replays every module of the library.

This README states the setting, the definitions and the main theorems. It is meant to be read
on its own; the Lean files linked below are the authoritative statements.

## Contents

- [Setting and definitions](#setting-and-definitions)
- [Main theorems](#main-theorems)
- [Multiwell landscapes with tied saddles](#multiwell-landscapes-with-tied-saddles)
- [Slow spectrum of multiwell landscapes](#slow-spectrum-of-multiwell-landscapes)
- [Hierarchy of multiwell landscapes](#hierarchy-of-multiwell-landscapes)
- [Palomar entries](#palomar-entries)
- [Relation to the literature](#relation-to-the-literature)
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
  $0$. In every asymptotic estimate of the two-well theorems below the right-hand side
  of the bound tends to $0$ while the expansion tends to $1$, so for small $\varepsilon$ the bounds
  force the quantities involved to be finite and nonzero; the conventions do not weaken the
  statements. (The multiwell expansions tend to their own leading terms; see
  [the multiwell section](#multiwell-landscapes-with-tied-saddles).)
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
\mathrm{ca}\mathrm p_\varepsilon(A,B) = \inf\Bigl\lbrace
\varepsilon\int |g|^2\ \mathrm d\mu_\varepsilon \mathrel{:}
g \text{ a weak gradient of } u,\ u, g \in L^2(\mu_\varepsilon),\quad
u = 1 \text{ a.e. on } \mathrm{int}\ A,\ u = 0 \text{ a.e. on } \mathrm{int}\ B \Bigr\rbrace
\in [0,\infty].
$$

### Generator and mean hitting time

The generator of the diffusion is
$\mathcal L_\varepsilon = \varepsilon\Delta - \nabla U\cdot\nabla$.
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
d_\varepsilon(A,B) = \inf_\gamma \int_0^1 e^{U(\gamma(t))/\varepsilon}
  \ |\gamma'(t)|\ \mathrm dt \in [0,\infty],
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
V_\varepsilon(A,B) = \inf_{\Sigma \in \mathcal S(A,B)}
\int_\Sigma e^{-U/\varepsilon}\ \mathrm d\mathcal H^{d-1} \in [0,\infty],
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

[`saddleZ`](EyringKramer/Frozen/Defs/SaddleZ.lean) `V ε` is

$$
Z_\varepsilon =
  \int_{e^\perp} e^{-y^{\mathsf T}H_z y/(2\varepsilon)}\ \mathrm d\mathcal H^{d-1}(y)
$$

$\bigl(= (2\pi\varepsilon)^{(d-1)/2}/\sqrt{\det Q}\bigr)$.

[`saddleK`](EyringKramer/Frozen/Defs/SaddleK.lean) `V ε` is the capacity prefactor
$K_\varepsilon = \varepsilon\ e^{-H/\varepsilon} Z_\varepsilon / I_\varepsilon$.

[`ekTime`](EyringKramer/Frozen/Defs/EkTime.lean) `V ε` is the leading Eyring–Kramers time

$$
T_{\mathrm{EK}}(\varepsilon) = \frac{2\pi}{\lambda}
  \sqrt{\frac{|\det H_z|}{\det H_a}}\ e^{(H - U(m_a))/\varepsilon}.
$$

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

[`IsCorrectorSeq`](EyringKramer/Frozen/Defs/IsCorrectorSeq.lean) `D p`: the polynomials
$(p_k)_{k\in\mathbb N}$ satisfy, for every $k \ge 1$, the corrector recursion

$$
\mathcal A p_k = -\partial_e P_{k+2} - \sum_{j=1}^{k-1}\Bigl[\nabla P_{j+2}\cdot\nabla p_{k-j} -
\lambda\ \sigma\ (\partial_e P_{j+2})\ p_{k-j}\Bigr]
$$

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
  $\gamma_z = \mathcal N(0, S_z^{-1})$, which is $\mathcal N(0, \mathrm{diag}(\lambda, Q)^{-1})$
  in the coordinates $(\sigma, y)$.
- [`massCoeff`](EyringKramer/Frozen/Defs/MassCoeff.lean) `S hS P n` is the mass coefficient
  $a_n = \mathbb E_S[w_{2n}]$, with $w$ built from $P$. It is used with $S = H_a$ and
  $P = (P_j^a)$.
- [`timeCoeff`](EyringKramer/Frozen/Defs/TimeCoeff.lean) `a b n` is defined for arbitrary real
  sequences by $c_0 = 1$ and $c_n = a_n - \sum_{j=1}^n b_j c_{n-j}$ for $n \ge 1$. With the
  mass and capacity coefficients ($a_0 = b_0 = 1$) these are the coefficients of the quotient
  $\sum a_n\varepsilon^n / \sum b_n\varepsilon^n$.
- [`derivTensor`](EyringKramer/Frozen/Defs/DerivTensor.lean) `U hU x n i` is the derivative
  tensor $D^nU(x)[e_{i_0},\dots,e_{i_{n-1}}]$ in the standard basis $(e_k)$ of $\mathbb R^d$.

[`laplaceTerm`](EyringKramer/Frozen/Defs/LaplaceTerm.lean) `U hU x C` is the Laplace
correction of $U$ at $x$ for a matrix $C$: with $T_{ijk} = D^3U(x)[e_i,e_j,e_k]$,
$F_{ijkl} = D^4U(x)[e_i,e_j,e_k,e_l]$ and $t_k = \sum_{i,j}T_{ijk}C_{ij}$,

$$
G(x; C) = \frac18\sum_{k,l} t_kC_{kl}t_l +
\frac1{12}\sum_{i,j,k,l,m,n}T_{ijk}T_{lmn}C_{il}C_{jm}C_{kn} -
\frac18\sum_{i,j,k,l}F_{ijkl}C_{ij}C_{kl}.
$$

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

First, $\mathrm{ca}\mathrm p_\varepsilon(A,B) / K_\varepsilon = 1 + O(\varepsilon)$.

Also, $\lambda \gt 0$, $|e| = 1$ and $S_z = H_z + 2\lambda ee^{\mathsf T}$ is positive definite, and
for every corrector sequence $p$ of the saddle data: $b_0 = 1$, and for every
$M \in \mathbb N$

$$
\frac{\mathrm{ca}\mathrm p_\varepsilon(A,B)}{K_\varepsilon} = \sum_{n=0}^M b_n\varepsilon^n +
O(\varepsilon^{M+1}),
$$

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

**Exponentially accurate capacity formula.** There are $C$, $c \gt 0$ and $\varepsilon_0 \gt 0$ with

$$
\Bigl|\frac{T_\varepsilon(x)\ \mathrm{ca}\mathrm p_\varepsilon(A,B)}{M_{a,\varepsilon}} - 1\Bigr|
\le C e^{-c/\varepsilon} \qquad (\varepsilon \le \varepsilon_0,\ x \in K);
$$

**Geometric formula.**

$$
T_\varepsilon(x) =
\frac{M_{a,\varepsilon}\ d_\varepsilon(A,B)}
     {\varepsilon\ e^{H/\varepsilon}\ V_\varepsilon(A,B)}\ \bigl(1 + O(\varepsilon)\bigr)
$$

in the precise form

$$
\Bigl|T_\varepsilon(x) \Big/ \Bigl(M_{a,\varepsilon} \Big/ \frac{\varepsilon e^{H/\varepsilon}
V_\varepsilon(A,B)}{d_\varepsilon(A,B)}\Bigr) - 1\Bigr| \le C\varepsilon;
$$

**Full expansion.** $\lambda \gt 0$, $|e| = 1$, and $S_z$ and $H_a$ are positive definite. For every
corrector sequence $p$ of the saddle data and every $M \in \mathbb N$,

$$
\frac{T_\varepsilon(x)}{T_{\mathrm{EK}}(\varepsilon)} = \sum_{n=0}^M c_n\varepsilon^n +
O(\varepsilon^{M+1}),
$$

where $c_n$ = `timeCoeff a b n` with the mass coefficients $a_n = \mathbb E_{H_a}[w_{2n}(P^a)]$
and the capacity coefficients $b_n$ of the saddle. The constant term is $c_0 = 1$.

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
\frac{\mathrm{ca}\mathrm p_\varepsilon(A,B)}
     {\varepsilon\ e^{H/\varepsilon}\ V_\varepsilon(A,B)/d_\varepsilon(A,B)} = 1 + O(\varepsilon).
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
$m_a$, $m_b$, $z$) and constants $a, b, \alpha, c \gt 0$ with the following properties.

$U(m_a) = U(m_b) = 0$, $D^2U(m_a) = D^2U(m_b) = \mathrm{diag}(\alpha, b)$ and
$H_z = \mathrm{diag}(-a, b)$.

For some $\rho \gt 0$, $U$ is exactly quadratic near the minima, with
$U(x) = \tfrac12\bigl(\alpha(x_0 - m_0)^2 + b(x_1 - m_1)^2\bigr)$ for $x \in B(m, \rho)$,
for both $m = (m_0, m_1) \in \lbrace m_a, m_b\rbrace$.

There is $r_0 \gt 0$ such that for all terminals with $A \subseteq B(m_a, r_0)$ and
$B \subseteq B(m_b, r_0)$:

$$
\frac{\mathrm{ca}\mathrm p_\varepsilon(A,B)}
     {\varepsilon\ e^{H/\varepsilon}\ V_\varepsilon(A,B)/d_\varepsilon(A,B)}
  = 1 - \frac{c}{ab}\varepsilon + O(\varepsilon^2),
$$

and for every family $T_\varepsilon$ of mean hitting times of $B$

$$
\frac{T_\varepsilon(m_a)}{\frac{2\pi}{\sqrt{a\alpha}}e^{H/\varepsilon}} = 1 +
\frac{c}{ab}\varepsilon + O(\varepsilon^2) \quad\text{and}\quad
\frac{T_\varepsilon(m_a)}{\frac{2\pi}{\sqrt{a\alpha}}e^{H/\varepsilon}} = 1 +
\frac{c}{ab}\varepsilon + \frac{c^2(5a - 3b)}{2a^2b^2(a+b)}\varepsilon^2 + O(\varepsilon^3);
$$

$\lambda \gt 0$, $|e| = 1$, $S_z$ is positive definite and every corrector sequence of the saddle
data has $p_1 = 0$, $p_2 = -\frac{c}{a+b}\ \sigma\ \bigl(\xi_1^2 + \frac1a\bigr)$
with $\sigma = e\cdot\xi$, and
$b_2 = \frac{c^2(5b - 3a)}{2a^2b^2(a+b)}$.

Here $e = (1,0)$ by the sign convention of `saddleAxis` (so $\sigma = \xi_0$), $\lambda = a$ and
$\frac{2\pi}{\sqrt{a\alpha}}e^{H/\varepsilon} = T_{\mathrm{EK}}(\varepsilon)$,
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
\frac{T_\varepsilon(m_a)}{\sqrt2\ \pi\ e^{1/(4\varepsilon)}} = 1 + \frac32\varepsilon +
\frac{57}8\varepsilon^2 + O(\varepsilon^3).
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
b_1 = \mathbb E_{S_z}\bigl[\tfrac12P_3^2 - P_4\bigr] -
  \mathbb E_{S_z}\bigl[(\partial_eP_3)(-p_1)\bigr],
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
b_2 = \mathbb E_S\Bigl[w_4 + 2w_3(r_1)_e + w_2\bigl(|r_1|^2 + 2(r_2)_e\bigr) + 2w_1\ r_1\cdot r_2 +
|r_2|^2\Bigr].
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
\partial_eP_3 = s_0 + \sum_i a_i\bigl(\zeta_i^2 - \nu_i^{-1}\bigr) + \sum_{i \lt j}
a_{ij}\ \zeta_i\zeta_j,
$$

then

$$
\mathbb E_S\bigl[(\partial_eP_3)(-p_1)\bigr] = \frac{s_0^2}{\lambda} +
  \sum_i\frac{2a_i^2}{\nu_i^2(\lambda + 2\nu_i)} +
  \sum_{i \lt j}\frac{a_{ij}^2}{\nu_i\nu_j(\lambda + \nu_i + \nu_j)}.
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
[EyringKramer/Frozen/Thm/CapCoeffJetDependence.lean](
  EyringKramer/Frozen/Thm/CapCoeffJetDependence.lean)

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
[EyringKramer/Frozen/Thm/TimeCoeffJetDependence.lean](
  EyringKramer/Frozen/Thm/TimeCoeffJetDependence.lean)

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

$$
R = \frac{s_0^2}{\lambda} + \sum_i \frac{2M_{ii}^2}{\nu_i^2(\lambda + 2\nu_i)} +
  \sum_{i \lt j}\frac{4M_{ij}^2}{\nu_i\nu_j(\lambda + \nu_i + \nu_j)}.
$$

(Since $\lambda$ and all $\nu_i$ are positive, $R \ge 0$.)

The term $R$ comes from the first corrector $p_1$, the solution of
$\mathcal A p_1 = -\partial_e P_3$.

#### massCoeff_one_eq_laplaceTerm

**$a_1$ in derivatives.** `EyringKramer.massCoeff_one_eq_laplaceTerm`,
[EyringKramer/Frozen/Thm/MassCoeffOneDerivatives.lean](
  EyringKramer/Frozen/Thm/MassCoeffOneDerivatives.lean)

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
[EyringKramer/Frozen/Thm/CapCoeffOneDerivatives.lean](
  EyringKramer/Frozen/Thm/CapCoeffOneDerivatives.lean)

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
[EyringKramer/Frozen/Thm/TimeCoeffOneDerivatives.lean](
  EyringKramer/Frozen/Thm/TimeCoeffOneDerivatives.lean)

With the same positivity facts and $H_a$ positive definite, for every orthonormal eigenbasis of
$S_z$ and every corrector sequence $p$, the first-order coefficient of the mean hitting time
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
[EyringKramer/Frozen/Thm/CorrectorSeqExistsUnique.lean](
  EyringKramer/Frozen/Thm/CorrectorSeqExistsUnique.lean)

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
[EyringKramer/Frozen/Thm/MeanHittingTimeExistsUnique.lean](
  EyringKramer/Frozen/Thm/MeanHittingTimeExistsUnique.lean)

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

## Multiwell landscapes with tied saddles

The second part of the library treats a Morse potential with arbitrarily many minima and saddles,
in the case where the relevant saddles all have the same height $H$ and index one. The clusters
(connected components of $\lbrace U \lt H\rbrace$) and the saddles at height $H$ form a
multigraph. The theorems work on a finite connected set $\mathcal V$ of clusters together with a
finite set $\mathcal E$ of height saddles that contains every height saddle joining two distinct
clusters at least one of which lies in $\mathcal V$ (`ClusterGraph`). Given starting data
(`ClusterStart`: a level $h \lt H$, target clusters $D \subseteq \mathcal V$ and a starting
cluster $u \in \mathcal V \setminus D$ containing a minimum at height $h$, where every minimum
outside the target clusters has height at least $h$ and those of height exactly $h$ lie in
clusters of $\mathcal V$), the mean hitting time of the union $B$ of small balls around the
minima in the target clusters is given, uniformly on compact subsets of $u$ and up to
exponentially small relative errors, by a grounded network problem on $(\mathcal V, \mathcal E)$
with local saddle conductances and cluster masses as data. The library proves full asymptotic
expansions of these ingredients, the resulting all-orders expansion of the mean hitting time on
compact subsets of $u$, and explicit first-order coefficients.

All definitions and theorems of this part are in the namespace `EyringKramer.Multiwell`, in
[`EyringKramer/Frozen/Defs/Multiwell/`](EyringKramer/Frozen/Defs/Multiwell) and
[`EyringKramer/Frozen/Thm/Multiwell/`](EyringKramer/Frozen/Thm/Multiwell). The conventions of
the first part apply (noise $\varepsilon \in (0,1]$, the meaning of $O(\varepsilon^k)$, Lean's
conventions for division and integrals), except that the multiwell expansions do not all tend to
$1$: each tends to its own leading term. The quantities expanded are real numbers (integrals of
continuous functions over compact sets, attained minima, classical solutions) divided by
positive scales, and the theorems assert the positivity of the leading terms where a ratio
depends on it ($S_\varepsilon$, $t_0(u)$, $M^{(0)}(u)$ and $g_z$ in the network and two-cluster
theorems). The cluster mass expansion concerns the free clusters $v \in \mathcal V \setminus D$
only. For such $v$, the leading coefficient $M^{(0)}(v)$ is $0$ when $v$ has no minimum at
height $h$, and the expansion then states that the normalized mass of $v$ is
$O(\varepsilon^{N+1})$ for every $N$. The polynomial calculus of the first part (`jet`,
`gaussMean`, `CorrectorData`, `IsCorrectorSeq`, `capCoeff`, `massCoeff`, `laplaceTerm`) is reused
unchanged. Below, $\overline B(m, r)$ is a closed ball.

### Multiwell setting and definitions

#### The potential and the common height

- [`MorsePotential d`](EyringKramer/Frozen/Defs/Multiwell/MorsePotential.lean) is a function
  $U : \mathbb R^d \to \mathbb R$ (field `U`) with $d \ge 1$, $U \in C^\infty$, a quadratic lower
  bound $U(x) \ge a|x|^2 - b$ with $a \gt 0$, the confinement condition
  $\tfrac14|\nabla U(x)|^2 - \tfrac12\Delta U(x) \ge 1$ outside some compact set, and the Morse
  property $\det D^2U(x) \ne 0$ at every critical point $x$. No bound on the number of critical
  points and no ordering of their heights is assumed.
- [`CommonHeight U`](EyringKramer/Frozen/Defs/Multiwell/CommonHeight.lean) is a level $H$ (field
  `H`) such that every critical point $x$ with $U(x) = H$ has Morse index one: the characteristic
  polynomial of $D^2U(x)$ has exactly one negative root counted with multiplicity.
- [`IsCluster L Ω`](EyringKramer/Frozen/Defs/Multiwell/IsCluster.lean): $\Omega$ is a connected
  component of the open sublevel set $\lbrace U \lt H\rbrace$ (a *cluster*).
- [`HeightSaddle L`](EyringKramer/Frozen/Defs/Multiwell/HeightSaddle.lean) is the type of
  critical points $z$ with $U(z) = H$ (the *height saddles*), as a subtype of $\mathbb R^d$.

#### Saddle data at a height saddle

For a height saddle $z$, the following repeat the saddle data of the first part with $z$ in place
of the single saddle.

- [`z.proj`](EyringKramer/Frozen/Defs/Multiwell/HeightSaddleProj.lean) is the spectral projection
  $\Pi_z = \mathbf 1_{(-\infty,0)}(D^2U(z))$.
- [`z.axis`](EyringKramer/Frozen/Defs/Multiwell/HeightSaddleAxis.lean) is the canonical unit
  vector $e_z = \Pi_z e_k / \sqrt{(\Pi_z)_{kk}}$, where $k$ is the first index at which the
  diagonal of $\Pi_z$ is maximal.
- [`z.lam`](EyringKramer/Frozen/Defs/Multiwell/HeightSaddleLam.lean) is
  $\lambda_z = -e_z^{\mathsf T} D^2U(z) e_z$.
- [`z.precision`](EyringKramer/Frozen/Defs/Multiwell/HeightSaddlePrecision.lean) is
  $S_z = D^2U(z) + 2\lambda_z e_ze_z^{\mathsf T}$.
- [`saddleQuadratics z x`](EyringKramer/Frozen/Defs/Multiwell/SaddleQuadratics.lean) is the pair
  $\bigl(q_1(x), q_2(x)\bigr) = \bigl(\tfrac12\lambda_z s^2, \tfrac12 y^{\mathsf T}S_z y\bigr)$,
  where $s = (x - z)\cdot e_z$ and $y = x - z - s e_z$.
- [`SaddleFrame z`](EyringKramer/Frozen/Defs/Multiwell/SaddleFrame.lean) is the proposition
  $\lambda_z \gt 0$, $|e_z| = 1$ and $S_z$ positive definite;
  [`F.data`](EyringKramer/Frozen/Defs/Multiwell/SaddleFrameData.lean) is then the corrector data
  $(\lambda_z, e_z, S_z, (P_j^z)_j)$, with $P_j^z$ the Taylor polynomials of $U$ at $z$. We write
  $b_n(z)$ for its capacity coefficients `capCoeff F.data p hp n`.
- [`saddleCorrection F p hp`](EyringKramer/Frozen/Defs/Multiwell/SaddleCorrection.lean) is
  $R_z = \mathbb E_{S_z}\bigl[(\partial_{e_z}P_3^z)(-p_1)\bigr]$, the corrector term of the first
  capacity coefficient.
- [`saddleLeading z`](EyringKramer/Frozen/Defs/Multiwell/SaddleLeading.lean) is the leading
  conductance factor
  $g_z = (2\pi)^{d/2}\lambda_z / \bigl(2\pi\sqrt{|\det D^2U(z)|}\bigr)$.

#### Local saddle boxes and conductances

- [`SaddleBox z`](EyringKramer/Frozen/Defs/Multiwell/SaddleBox.lean) is a radius $r \gt 0$ and a
  smooth nondecreasing profile $\rho : \mathbb R \to [0,1]$ (fields `r`, `p`) such that
  $\rho(s) = \mathbf 1_{s \gt 0}$ whenever $\tfrac12\lambda_z s^2 \ge r/256$, and, writing
  $q_1, q_2$ for the saddle quadratics and $s = (x - z)\cdot e_z$:
  - $|U(x) - (H - q_1(x) + q_2(x))| \le \tfrac18(q_1(x) + q_2(x))$ when $q_1(x) \le 4r$ and
    $q_2(x) \le r$;
  - $\mathrm{sign}(s)\ \partial_{e_z}U(x) \le -\tfrac78\lambda_z|s|$ when
    $r/256 \le q_1(x) \le 4r$ and $q_2(x) \le r$.
- [`N.domain`](EyringKramer/Frozen/Defs/Multiwell/SaddleBoxDomain.lean) is the open box
  $\mathcal B = \lbrace q_1 \lt 4r,\ q_2 \lt r\rbrace$.

[`IsSaddleConductance N ε κ`](EyringKramer/Frozen/Defs/Multiwell/IsSaddleConductance.lean):
with the lifting $\ell(x) = \rho\bigl((x - z)\cdot e_z\bigr)$, $\kappa$ is the attained minimum

$$
\kappa = \min\Bigl\lbrace \varepsilon\int_{\mathcal B} |\nabla\ell + g|^2
e^{-U/\varepsilon}\ \mathrm dx \mathrel{:} g \text{ a weak gradient of } v,
  \ v, g \in L^2(\mathrm dx),\ v = 0 \text{ a.e. outside } \mathcal B\Bigr\rbrace,
$$

the Dirichlet energy of the box with boundary values given by the profile.

#### Clusters, the saddle graph and the starting data

- [`ClusterGraph L`](EyringKramer/Frozen/Defs/Multiwell/ClusterGraph.lean) consists of a finite
  nonempty set $\mathcal V$ of clusters (field `V`), a finite set $\mathcal E$ of height saddles
  (field `E`), and for every height saddle $z$ a sign $\sigma_z \in \lbrace 1, -1\rbrace$ and two
  clusters `tail z` and `head z` such that, for small $t \gt 0$,
  $z - t\sigma_ze_z$ lies in `tail z` and $z + t\sigma_ze_z$ in `head z`. Every edge of
  $\mathcal E$ has both endpoints in $\mathcal V$; every height saddle with two distinct endpoint
  clusters, at least one of them in $\mathcal V$, belongs to $\mathcal E$; and $\mathcal V$ is
  connected through the edges of $\mathcal E$.
- [`MinimumBalls L`](EyringKramer/Frozen/Defs/Multiwell/MinimumBalls.lean) is the finite set of
  all local minima of $U$ (field `minima`) with radii $r_m \gt 0$ such that the closed balls
  $\overline B(m, r_m)$ are pairwise disjoint; $\overline B(m, r_m)$ lies in the cluster of $m$ if
  $U(m) \lt H$ and in $\lbrace U \gt H\rbrace$ if $U(m) \gt H$; and each ball is forward invariant
  under the gradient flow $\dot x = -\nabla U(x)$, whose trajectories from the ball converge to $m$.
- [`ClusterStart G A`](EyringKramer/Frozen/Defs/Multiwell/ClusterStart.lean) is a level
  $h \lt H$ (field `h`), a nonempty set $D \subseteq \mathcal V$ of target clusters (field `D`), a
  starting cluster $u \in \mathcal V \setminus D$ (field `u`) and a minimum $m \in u$ with
  $U(m) = h$, such that every minimum outside the target clusters has height at least $h$, and
  every such minimum of height exactly $h$ lies in a cluster of $\mathcal V$.

[`absorbingSet P`](EyringKramer/Frozen/Defs/Multiwell/AbsorbingSet.lean) is

$$
B = \bigcup\lbrace \overline B(m, r_m) \mathrel{:} m \text{ a local minimum in a target
cluster}\rbrace.
$$

- [`SaddleNeighborhoods A h`](EyringKramer/Frozen/Defs/Multiwell/SaddleNeighborhoods.lean) is an
  internal level $s$ with $h \lt s \lt H$ and a saddle box at every height saddle such that every
  critical point below $H$ lies below $s$, $\Omega \cap \lbrace U \lt s\rbrace$ is path-connected
  for every cluster $\Omega$, the balls of the minima below $H$ lie in $\lbrace U \lt s\rbrace$,
  and the closed boxes lie in $\lbrace U \gt s\rbrace$, are pairwise disjoint and do not meet any
  minimum ball.

#### The mean hitting time of a union of minimum balls

- [`IsMinimumBallTarget U B`](EyringKramer/Frozen/Defs/Multiwell/IsMinimumBallTarget.lean):
  $B$ is a finite nonempty union of pairwise disjoint closed balls of positive radius centered at
  local minima of $U$.
- [`IsNetworkMeanHittingTime U hB ε T`](
  EyringKramer/Frozen/Defs/Multiwell/IsNetworkMeanHittingTime.lean):
  $T$ is the least nonnegative classical solution of $-\mathcal L_\varepsilon T = 1$ off $B$,
  $T = 0$ on $B$; that is, $T$ is continuous, vanishes on $B$, is $C^2$ on
  $\mathbb R^d \setminus B$ with $\varepsilon\Delta T - \nabla U\cdot\nabla T = -1$ there, is
  nonnegative, and $T \le f$ pointwise for every other such $f$. As in the first part, this is
  the analytic characterization of $x \mapsto \mathbb E_x\tau_B$; the diffusion itself is not
  formalized.

#### The grounded network

Let $I = \mathcal V \setminus D$ be the free clusters.

- [`edgeDifference G D z f`](EyringKramer/Frozen/Defs/Multiwell/EdgeDifference.lean) is
  $(\nabla f)_z = f(\mathrm{head}\ z) - f(\mathrm{tail}\ z)$ for $f : I \to \mathbb R$ extended by
  zero on the target clusters.
- [`groundedLaplacian G D g`](EyringKramer/Frozen/Defs/Multiwell/GroundedLaplacian.lean) is the
  $I \times I$ matrix with entries
  $\mathsf L_{vw}(g) = \sum_{z \in \mathcal E} g_z (\nabla\delta_v)(z)(\nabla\delta_w)(z)$
  for arbitrary real edge weights $g$.
- [`groundedGreen G D g h`](EyringKramer/Frozen/Defs/Multiwell/GroundedGreen.lean) is
  $\mathsf G(g) = \mathsf L(g)^{-1}$, given a proof `h` that $\det\mathsf L(g)$ is a unit.
- [`networkTimeCoeff G C M n`](EyringKramer/Frozen/Defs/Multiwell/NetworkTimeCoeff.lean) is defined
  for a matrix $\mathsf G$ and sequences of matrices $C_n$ and vectors $M_n$ by the recursion
  $t_n = \mathsf G\bigl(M_n - \sum_{j=1}^n C_j t_{n-j}\bigr)$.

#### Cluster masses

- [`clusterMass A hv ε`](EyringKramer/Frozen/Defs/Multiwell/ClusterMass.lean) is
  $M_\varepsilon(v) = \int e^{-U/\varepsilon}\ \mathrm dx$ over the union of the balls
  $\overline B(m, r_m)$ of the minima $m \in v$.
- [`minimumMassLeading A m`](EyringKramer/Frozen/Defs/Multiwell/MinimumMassLeading.lean) is
  $\mu_m = (2\pi)^{d/2}/\sqrt{\det D^2U(m)}$.
- [`clusterMassLeading A h hv`](EyringKramer/Frozen/Defs/Multiwell/ClusterMassLeading.lean) is
  $M^{(0)}(v) = \sum \mu_m$ over the minima $m \in v$ with $U(m) = h$.
- [`clusterMassCoeff A h hv Q n`](EyringKramer/Frozen/Defs/Multiwell/ClusterMassCoeff.lean) is
  $M^{(n)}(v) = \sum \mu_m\ a_n(m)$ over the same minima, where
  $a_n(m)$ is the mass coefficient `massCoeff` of the Hessian $D^2U(m)$ and the Taylor polynomials
  $(P_j^m)_j$ of $U$ at $m$, and `Q` proves
  that all the Hessians $D^2U(m)$ are positive definite.
- [`clusterMassFirst A h hv Q`](EyringKramer/Frozen/Defs/Multiwell/ClusterMassFirst.lean) is
  $M^{(1)}(v)/M^{(0)}(v)$ if $M^{(0)}(v) \gt 0$, and $0$ otherwise.

### Multiwell main theorems

Unless stated otherwise, $U$ is a Morse potential, $H$ a common height, $G$ a cluster graph, $A$
the minimum balls and $P$ starting data with level $h$, target clusters $D$ and starting cluster
$u$; $B$ is the absorbing set. Each theorem is followed by its exact Lean statement.

#### HeightSaddle.axis_spec

**Canonical spectral data at a height saddle.** `EyringKramer.Multiwell.HeightSaddle.axis_spec`,
[EyringKramer/Frozen/Thm/Multiwell/HeightSaddleAxisSpec.lean](
  EyringKramer/Frozen/Thm/Multiwell/HeightSaddleAxisSpec.lean)

For every height saddle $z$: $\lambda_z \gt 0$; $|e_z| = 1$; $D^2U(z)e_z = -\lambda_ze_z$; the
negative roots of the characteristic polynomial of $D^2U(z)$, as a multiset, are exactly
$\lbrace -\lambda_z\rbrace$; every unit vector $v$ with $D^2U(z)v = -\lambda_zv$ equals $e_z$ or
$-e_z$; $\Pi_z = e_ze_z^{\mathsf T}$; $S_z$ is positive definite; and the first coordinate of
$e_z$ of maximal absolute value is positive.

<details><summary>Lean statement</summary>

```lean
theorem HeightSaddle.axis_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    0 < z.lam ∧ ‖z.axis‖ = 1 ∧
    hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis = (-z.lam) • WithLp.ofLp z.axis ∧
    (hessianMatrix U.U U.smooth z.val).charpoly.roots.filter (fun r => r < 0) = {-z.lam} ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp v = (-z.lam) • WithLp.ofLp v →
        v = z.axis ∨ v = -z.axis) ∧
    z.proj = vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis) ∧
    z.precision.PosDef ∧
    ∃ k : Fin d, 0 < z.axis k ∧
      (∀ i, |z.axis i| ≤ z.axis k) ∧ (∀ i < k, |z.axis i| < z.axis k)
```

</details>

#### saddleConductance_existsUnique

**Local saddle conductance.** `EyringKramer.Multiwell.saddleConductance_existsUnique`,
[EyringKramer/Frozen/Thm/Multiwell/SaddleConductanceExistsUnique.lean](
  EyringKramer/Frozen/Thm/Multiwell/SaddleConductanceExistsUnique.lean)

For every saddle box and every $\varepsilon \in (0,1]$ there is exactly one $\kappa$ with
`IsSaddleConductance N ε κ` (in particular the minimum is attained), and it is positive.

<details><summary>Lean statement</summary>

```lean
theorem saddleConductance_existsUnique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) :
    (∃! κ, IsSaddleConductance N ε κ) ∧
      ∀ κ, IsSaddleConductance N ε κ → 0 < κ
```

</details>

#### saddleConductance_expansion

**Saddle conductance expansion.** `EyringKramer.Multiwell.saddleConductance_expansion`,
[EyringKramer/Frozen/Thm/Multiwell/SaddleConductanceExpansion.lean](
  EyringKramer/Frozen/Thm/Multiwell/SaddleConductanceExpansion.lean)

Let $N$ be a saddle box at a height saddle $z$ whose closure meets none of the minimum balls.
Then $z$ has a saddle frame, and the conductances $\kappa_\varepsilon$ of the box satisfy, for
every corrector sequence $p$ of the saddle data and every $K \in \mathbb N$,

$$
\frac{\kappa_\varepsilon}{\varepsilon^{d/2} e^{-H/\varepsilon}} = g_z \sum_{n=0}^K
b_n(z)\ \varepsilon^n + O(\varepsilon^{K+1}).
$$

<details><summary>Lean statement</summary>

```lean
theorem saddleConductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∃ (F : SaddleFrame z) (κ : Ioc (0 : ℝ) 1 → ℝ),
      (∀ ε, IsSaddleConductance N ε (κ ε)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p) (K : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |κ ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) -
            saddleLeading z *
              ∑ n ∈ Finset.range (K + 1), capCoeff F.data p hp n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (K + 1)
```

</details>

#### networkMeanHittingTime_existsUnique

**Mean hitting time of a union of minimum balls.**
`EyringKramer.Multiwell.networkMeanHittingTime_existsUnique`,
[EyringKramer/Frozen/Thm/Multiwell/NetworkMeanHittingTimeExistsUnique.lean](
  EyringKramer/Frozen/Thm/Multiwell/NetworkMeanHittingTimeExistsUnique.lean)

For every set $B$ with `IsMinimumBallTarget U B`, that is, every finite nonempty union of
pairwise disjoint closed balls of positive radius centered at local minima of $U$, and every
$\varepsilon \in (0,1]$ there is exactly one $T$ with `IsNetworkMeanHittingTime U hB ε T`.

<details><summary>Lean statement</summary>

```lean
theorem networkMeanHittingTime_existsUnique {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    ∃! T, IsNetworkMeanHittingTime U hB ε T
```

</details>

#### clusterMass_expansion

**Cluster mass expansion.** `EyringKramer.Multiwell.clusterMass_expansion`,
[EyringKramer/Frozen/Thm/Multiwell/ClusterMassExpansion.lean](
  EyringKramer/Frozen/Thm/Multiwell/ClusterMassExpansion.lean)

The Hessians at all local minima are positive definite. The following hold for every
$N \in \mathbb N$.

For every minimum $m$ in a free cluster,

$$
\frac{1}{\varepsilon^{d/2}e^{-U(m)/\varepsilon}}\int_{\overline B(m, r_m)}
e^{-U/\varepsilon}\ \mathrm dx = \mu_m\sum_{n=0}^N a_n(m)\ \varepsilon^n + O(\varepsilon^{N+1});
$$

For every free cluster $v$,

$$
\frac{M_\varepsilon(v)}{\varepsilon^{d/2}e^{-h/\varepsilon}} = \sum_{n=0}^N
M^{(n)}(v)\ \varepsilon^n + O(\varepsilon^{N+1}).
$$

<details><summary>Lean statement</summary>

```lean
theorem clusterMass_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    ∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      (∀ (v : {v : ↥G.V // v.val ∉ P.D}) (m : ↥A.minima), m.val ∈ v.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)) /
              ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) -
            minimumMassLeading A m * ∑ n ∈ Finset.range (N + 1),
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n *
                (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1)) ∧
      ∀ (v : {v : ↥G.V // v.val ∉ P.D}) (N : ℕ),
        let hv := G.vertex_cluster v.val.val v.val.property
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |clusterMass A hv ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) -
            ∑ n ∈ Finset.range (N + 1), clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n| ≤
              C * (ε : ℝ) ^ (N + 1)
```

</details>

#### meanTime_network

**Exponentially accurate network formula.** `EyringKramer.Multiwell.meanTime_network`,
[EyringKramer/Frozen/Thm/Multiwell/MeanTimeNetwork.lean](
  EyringKramer/Frozen/Thm/Multiwell/MeanTimeNetwork.lean)

Saddle neighborhoods for the level $h$ exist, and $B$ satisfies `IsMinimumBallTarget` (a finite
union of disjoint minimum balls of positive radius). For every choice of saddle neighborhoods
there are the box conductances $\kappa_\varepsilon(z)$ of the edges $z \in \mathcal E$,
the grounded Laplacian
$\mathsf L(\kappa_\varepsilon)$ is invertible, and with $T_\varepsilon$ the mean hitting time of
$B$ the network mean

$$
S_\varepsilon = \bigl(\mathsf G(\kappa_\varepsilon) M_\varepsilon\bigr)(u)
$$

of the cluster masses is positive and, for every compact $K \subseteq u$, there are $C$,
$c \gt 0$ and $\varepsilon_0 \gt 0$ with

$$
\Bigl|\frac{T_\varepsilon(x)}{S_\varepsilon} - 1\Bigr| \le C e^{-c/\varepsilon} \qquad (\varepsilon
\le \varepsilon_0,\ x \in K).
$$

<details><summary>Lean statement</summary>

```lean
theorem meanTime_network {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let B := absorbingSet P
    Nonempty (SaddleNeighborhoods A P.h) ∧
    ∃ hB : IsMinimumBallTarget U B, ∀ N : SaddleNeighborhoods A P.h,
      ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
          (Q : ∀ ε, IsUnit (groundedLaplacian G P.D (κ ε)).det)
          (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) ∧
        (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
        let S := fun ε => (groundedGreen G P.D (κ ε) (Q ε) *ᵥ fun v =>
          clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
        (∀ ε, 0 < S ε) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
          ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            ∀ x ∈ K, |T ε x / S ε - 1| ≤ C * Real.exp (-c / ε))
```

</details>

#### networkMeanTime_expansion

**Mean hitting time expansion on a network.** `EyringKramer.Multiwell.networkMeanTime_expansion`,
[EyringKramer/Frozen/Thm/Multiwell/NetworkMeanTimeExpansion.lean](
  EyringKramer/Frozen/Thm/Multiwell/NetworkMeanTimeExpansion.lean)

$B$ satisfies `IsMinimumBallTarget`, the Hessians at the minima are positive definite,
every edge $z \in \mathcal E$ has a saddle frame and corrector sequences, and the leading grounded
Laplacian $\mathsf L(g)$, $g = (g_z)_{z \in \mathcal E}$, is invertible. Let
$\mathsf G_0 = \mathsf L(g)^{-1}$, $C_n = \mathsf L\bigl((g_z b_n(z))_z\bigr)$, let
$t_n$ = `networkTimeCoeff G₀ C M n` be the time coefficients (with $M_n = M^{(n)}$),
$t^{(0)} = \mathsf G_0 M^{(0)}$, and define the weights

$$
w_M(v) = \frac{M^{(0)}(v)\ \mathsf G_0(u, v)}{t^{(0)}(u)}, \qquad
w_E(z) = \frac{g_z\ \bigl(\nabla\mathsf G_0(u, \cdot)\bigr)_z
  \ \bigl(\nabla t^{(0)}\bigr)_z}{t^{(0)}(u)}.
$$

Let $T_\varepsilon$ be the mean hitting time of $B$. Then $t_0 = t^{(0)}$ and
$t^{(0)}(u) \gt 0$.

The first relative correction is

$$
\frac{t_1(u)}{t_0(u)} = \sum_{v \in I} w_M(v)\ \frac{M^{(1)}(v)}{M^{(0)}(v)} -
  \sum_{z \in \mathcal E} w_E(z)\ b_1(z),
$$

with `clusterMassFirst` in place of the quotient (it is $0$ when $M^{(0)}(v) = 0$), and
$\sum_v w_M(v) = \sum_z w_E(z) = 1$;

For every compact $K \subseteq u$ and every $N \in \mathbb N$, uniformly in $x \in K$,

$$
\frac{T_\varepsilon(x)}{e^{(H - h)/\varepsilon}} = \sum_{n=0}^N t_n(u)\ \varepsilon^n +
O(\varepsilon^{N+1}).
$$

<details><summary>Lean statement</summary>

```lean
theorem networkMeanTime_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let B := absorbingSet P
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    ∃ (hB : IsMinimumBallTarget U B)
        (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : ∀ z : ↥G.E, SaddleFrame z.val)
        (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
        (h₀ : IsUnit (groundedLaplacian G P.D g₀).det)
        (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
      let I := {v : ↥G.V // v.val ∉ P.D}
      let hv (v : I) : IsCluster L v.val.val := G.vertex_cluster v.val.val v.val.property
      let G₀ : Matrix I I ℝ := groundedGreen G P.D g₀ h₀
      let M₀ (v : I) : ℝ := clusterMassLeading A P.h (v := v.val.val) (hv v)
      let M (n : ℕ) (v : I) : ℝ := clusterMassCoeff A P.h (v := v.val.val) (hv v) Q n
      let b (z : ↥G.E) : ℕ → ℝ :=
        @capCoeff d (F z).data (p z)
          (show IsCorrectorSeq (F z).data (p z) from hp z)
      let C (n : ℕ) : Matrix I I ℝ := groundedLaplacian G P.D (fun z => g₀ z * b z n)
      let t : ℕ → I → ℝ := networkTimeCoeff G₀ C M
      let t₀ : I → ℝ := G₀ *ᵥ M₀
      let wM (v : I) : ℝ := M₀ v * G₀ P.u v / t₀ P.u
      let wE (z : ↥G.E) : ℝ := g₀ z * edgeDifference G P.D z (G₀ P.u) *
        edgeDifference G P.D z t₀ / t₀ P.u
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      t 0 = t₀ ∧ 0 < t₀ P.u ∧
      t 1 P.u / t₀ P.u =
        (∑ v, wM v * clusterMassFirst A P.h (v := v.val.val) (hv v) Q) -
          (∑ z, wE z * b z 1) ∧
      (∑ v, wM v) = 1 ∧ (∑ z, wE z) = 1 ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / Real.exp ((L.H - P.h) / ε) -
            ∑ n ∈ Finset.range (N + 1), t n P.u * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1))
```

</details>

#### twoCluster_meanTime

**Two clusters joined by one saddle.** `EyringKramer.Multiwell.twoCluster_meanTime`,
[EyringKramer/Frozen/Thm/Multiwell/TwoClusterMeanTime.lean](
  EyringKramer/Frozen/Thm/Multiwell/TwoClusterMeanTime.lean)

Suppose $\mathcal V = \lbrace u, \mathrm{target}\rbrace$, $D = \lbrace\mathrm{target}\rbrace$, and
$z$ is the only edge of $\mathcal E$ whose endpoints differ. Then $M^{(0)}(u) \gt 0$,
$g_z \gt 0$, and there are a saddle frame at $z$ and a corrector sequence such that, with

$$
c_1 = \frac{M^{(1)}(u)}{M^{(0)}(u)} - b_1(z) =
  \frac{\sum_{m} \mu_m\ G(m; D^2U(m)^{-1})}{M^{(0)}(u)} - G(z; S_z^{-1}) + R_z
$$

(the sum over the minima $m \in u$ with $U(m) = h$, $G$ the Laplace correction `laplaceTerm`), for
every compact $K \subseteq u$, uniformly in $x \in K$,

$$
\frac{T_\varepsilon(x)}{\frac{M^{(0)}(u)}{g_z}\ e^{(H - h)/\varepsilon}} = 1 + c_1\varepsilon +
O(\varepsilon^2).
$$

(In Lean the denominator is written as the quotient of the leading mass
$\varepsilon^{d/2}e^{-h/\varepsilon}M^{(0)}(u)$ by the leading conductance
$\varepsilon^{d/2}e^{-H/\varepsilon}g_z$.)

<details><summary>Lean statement</summary>

```lean
theorem twoCluster_meanTime {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (target : Set (EuclideanSpace ℝ (Fin d))) (hD : P.D = {target})
    (hV : G.V = {P.u.val.val, target}) (z : ↥G.E)
    (hz : G.tail z.val ≠ G.head z.val)
    (hE : ∀ e : ↥G.E, G.tail e.val ≠ G.head e.val → e = z) :
    let B := absorbingSet P
    let hv := G.vertex_cluster P.u.val.val P.u.val.property
    let M₀ := clusterMassLeading A P.h hv
    let g₀ := saddleLeading z.val
    ∃ (hB : IsMinimumBallTarget U B)
        (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : SaddleFrame z.val)
        (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
        (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
      let c₁ := clusterMassFirst A P.h hv Q - capCoeff F.data p hp 1
      let lead := fun (ε : Ioc (0 : ℝ) 1) =>
        ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε) * M₀) /
          ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) * g₀)
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      0 < M₀ ∧ 0 < g₀ ∧
      c₁ = ((∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
          m.val ∈ P.u.val.val ∧ U.U m.val = P.h),
        minimumMassLeading A m *
          laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) / M₀) -
        laplaceTerm U.U U.smooth z.val.val z.val.precision⁻¹ + saddleCorrection F p hp ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / lead ε - (1 + (ε : ℝ) * c₁)| ≤ C * (ε : ℝ) ^ 2)
```

</details>

#### first_local_coefficients

**First local coefficients.** `EyringKramer.Multiwell.first_local_coefficients`,
[EyringKramer/Frozen/Thm/Multiwell/FirstLocalCoefficients.lean](
  EyringKramer/Frozen/Thm/Multiwell/FirstLocalCoefficients.lean)

The Hessians at all local minima are positive definite and $a_1(m) = G(m; D^2U(m)^{-1})$ for every
minimum $m$; every height saddle $z$ has a saddle frame for which every corrector sequence
satisfies $b_1(z) = G(z; S_z^{-1}) - R_z$.

<details><summary>Lean statement</summary>

```lean
theorem first_local_coefficients {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) :
    (∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      ∀ m : ↥A.minima,
        massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
          laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
    ∀ z : HeightSaddle L, ∃ F : SaddleFrame z, ∀ p (hp : IsCorrectorSeq F.data p),
      capCoeff F.data p hp 1 = laplaceTerm U.U U.smooth z.val z.precision⁻¹ -
        saddleCorrection F p hp
```

</details>

The formula for $R_z$ is given in
[`saddleCorrection_eq_spectral`](#saddlecorrection_eq_spectral).

#### saddleCorrection_eq_spectral

**The saddle correction in derivatives.** `EyringKramer.Multiwell.saddleCorrection_eq_spectral`,
[EyringKramer/Frozen/Thm/Multiwell/SaddleCorrectionSpectral.lean][saddle-correction-spectral]

Every height saddle $z$ has a saddle frame, $S_z$ has an orthonormal eigenbasis, and for every
corrector sequence and every orthonormal eigenbasis $v_1,\dots,v_d$ of $S_z$ with eigenvalues
$\nu_i$, with $M_{ij} = \tfrac12 D^3U(z)[e_z, v_i, v_j]$ and $s_0 = \sum_i M_{ii}/\nu_i$,

$$
R_z = \frac{s_0^2}{\lambda_z} + \sum_i \frac{2M_{ii}^2}{\nu_i^2(\lambda_z + 2\nu_i)}
    + \sum_{i \lt j}\frac{4M_{ij}^2}{\nu_i\nu_j(\lambda_z + \nu_i + \nu_j)}.
$$

<details><summary>Lean statement</summary>

```lean
theorem saddleCorrection_eq_spectral {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    ∃ F : SaddleFrame z,
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        ∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p),
        ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          (∀ i, z.precision *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![z.axis, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          saddleCorrection F p hp =
            s₀ ^ 2 / z.lam + (∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (z.lam + 2 * ν i))) +
              ∑ i, ∑ j, if i < j then
                4 * M i j ^ 2 / (ν i * ν j * (z.lam + ν i + ν j)) else 0
```

</details>

[saddle-correction-spectral]: EyringKramer/Frozen/Thm/Multiwell/SaddleCorrectionSpectral.lean

## Slow spectrum of multiwell landscapes

The third part studies the slow min–max values for the same cluster graph. Fix a level
$h \lt H$ and nonempty target clusters $D \subseteq \mathcal V$. Let $B$ be the union of the
closed minimum balls in $D$, and $I = \mathcal V \setminus D$ the free clusters. A free cluster
is slow if it contains a minimum at height $h$. The $k$-th continuum min–max value
$\lambda_k(\varepsilon)$ (for $k \ge 1$) is the infimum over $k$-dimensional weighted Sobolev
subspaces with zero data on $B$ of the supremum of the Dirichlet energy divided by the squared
weighted $L^2$ norm, taken over nonzero functions in the subspace. On the graph, grounding
means setting the values on $D$ to zero. The grounded pencil on $I$ is
$\mathsf L(\kappa_\varepsilon) - t\ \mathrm{diag}(M_\varepsilon)$,
where $\mathsf L(\kappa_\varepsilon)$ uses the saddle box conductances as edge weights and
$M_\varepsilon(v)$ is the mass of the minimum balls in $v$. Assume the depth and path conditions
[`DepthCondition`][DepthCondition] and [`PathCondition`][PathCondition], defined below. Under
these assumptions the slow continuum values differ from the lowest pencil roots by exponentially
small relative errors. The results count the slow values, identify the exponential scale of the
next value, and expand the scaled slow values to all orders when the corresponding leading
reduced-pencil root is simple.

Here the continuum spectrum refers to the Dirichlet form's variational min–max values. The
eigenvalues in the comparison and expansion are those of finite matrix pencils. In the single
slow cluster case the mean hitting time $T_\varepsilon$ is the pointwise least
nonnegative classical solution of $-\mathcal L_\varepsilon T_\varepsilon = 1$ off $B$, continuous
on $\mathbb R^d$ and zero on $B$.

The definitions and theorems below are in the namespace `EyringKramer.Multiwell.Spectral`, in
[`Defs/Multiwell/Spectral/`][spectral-defs] and [`Thm/Multiwell/Spectral/`][spectral-thms] under
`EyringKramer/Frozen/`. The same noise and asymptotic conventions apply.

### Spectral setting and definitions

#### The continuum Dirichlet form

[`DirichletGradient U ε B f g`][DirichletGradient] says that $f$ and $g$ belong to the scalar
and vector $L^2(\mu_\varepsilon)$ spaces, respectively, $g$ is the weak gradient of $f$, and
$f = 0$ Lebesgue-almost everywhere on $B$. Here
$\mu_\varepsilon(\mathrm dx) = e^{-U(x)/\varepsilon}\ \mathrm dx$ is the unnormalized Gibbs
measure.

[`minmaxValue A D ε k`][MinmaxValue] is

$$
\lambda_k(\varepsilon) = \inf_{\dim W = k}\ \sup_{0 \ne f \in W}
  \frac{\varepsilon\int |g|^2\ \mathrm d\mu_\varepsilon}
       {\int f^2\ \mathrm d\mu_\varepsilon},
$$

where $W$ ranges over real subspaces of $L^2(\mu_\varepsilon)$ all of whose elements admit
a gradient $g$ satisfying `DirichletGradient` for the union $B$ of closed target balls.

#### Slow clusters and barriers

- [`slowVertices G A D h`][SlowVertices] is the set $V_h$ of clusters in $I$ containing a local
  minimum of height $h$.
- [`relayVertices G A D h`][RelayVertices] is the complementary set $V_r = I \setminus V_h$
  of free clusters, which can be empty.
- [`DepthCondition G A D h`][DepthCondition] requires every minimum outside the target
  clusters to have height at least $h$ and every such minimum of height $h$ to lie in $I$.
- [`targetBarrier G A D hD hne m`][TargetBarrier] is the communication height $\Phi(m,B)$,
  the infimum over continuous paths $\gamma$ from $m$ to a point of $B$ of
  $\sup_{t\in[0,1]} U(\gamma(t))$.
- [`fastMinima G A D h`][FastMinima] consists of the local minima outside $B$ after excluding
  minima at height $h$ that belong to a free cluster.
- [`PathCondition G A D hD hne h`][PathCondition] requires
  $\Phi(m,B) - U(m) \lt H-h$ for every fast minimum $m$.
- [`fastBarrier G A D hD hne h ref href`][FastBarrier] uses a lowest reference minimum $m_v$
  in each cluster of $\mathcal V$. The barrier $J$ is the largest of zero and the following
  climbs. For every minimum $m$ in a slow cluster $v$, take the infimum of the maximum potential
  along continuous paths from $m$ to $m_v$ staying inside $v$, minus $U(m)$. For every fast
  minimum $m$ outside all slow clusters, take $\Phi(m,B) - U(m)$.

#### Finite pencils and coefficients

- [`pencilPolynomial C m`][PencilPolynomial] is the polynomial $\det(C - t\ \mathrm{diag}(m))$
  for a real square matrix $C$ and real diagonal weights $m$.
- [`pencilEigenvalue C m hC hm hroots k`][PencilEigenvalue] is the root with zero-based index $k$
  of that polynomial, ordered nondecreasingly with multiplicity. The arguments certify that
  $C$ is symmetric, each weight is positive, and the number of real roots counted with
  multiplicity equals the matrix size.
- [`kronReduction G A D h X hR`][KronReduction] is the Schur complement
  $X_{hh} - X_{hr} X_{rr}^{-1} X_{rh}$ on $V_h$ of a matrix $X$ on $I$, with blocks indexed by
  $V_h$ and $V_r$ and an invertible relay block $X_{rr}$.
- [`kronExtension G A D h X hR φ`][KronExtension] extends $\phi$ on $V_h$ to $I$ by assigning
  $-X_{rr}^{-1}X_{rh}\phi$ on $V_r$.
- [`energyShare G D ν ψ e`][EnergyShare] is
  $\omega_e = g_e(\nabla\psi)_e^2/\nu$ for $\nu \gt 0$, using the leading saddle conductance
  $g_e$ and the edge difference of $\psi$ extended by zero on $D$.
- [`massShare G A D h φ v`][MassShare] is $\pi_v = M^{(0)}(v)\phi(v)^2$ for a slow vertex
  $v$, with the leading cluster mass $M^{(0)}(v)$.

[`EigenvalueRecursion C M ν₀ ψ₀ ν ψ`][EigenvalueRecursion] prescribes the coefficients
$\nu_0,\psi_0$ of order zero for the scalar and vector series of the generalized eigenpair.
For every $n \ge 1$, using the matrix coefficients $C_j,M_j$, set

$$
r_n = \sum_{i+j+\ell=n,\ i,\ell\lt n} \nu_i M_j\psi_\ell -
  \sum_{j=1}^n C_j\psi_{n-j}.
$$

The recursion requires

$$
\nu_n = -\psi_0^{\mathsf T} r_n,\qquad
  (C_0-\nu_0 M_0)\psi_n = r_n+\nu_n M_0\psi_0,\qquad
  \psi_0^{\mathsf T}M_0\psi_n = 0.
$$

### Spectral main theorems

For the first three theorems, $U$ is a Morse potential, $H$ a common height, $G$ a cluster graph,
$A$ the minimum balls, $h \lt H$, and $D \subseteq \mathcal V$ nonempty. Both `DepthCondition` and
`PathCondition` hold. Write $n_h = |V_h|$ and $s_\varepsilon = e^{-(H-h)/\varepsilon}$. Each
theorem is followed by its exact Lean statement. In the prose, the ordered pencil values are
numbered starting from one, in step with the continuum min–max values.

#### networkComparison

**Network comparison for the slow min–max values.**
`EyringKramer.Multiwell.Spectral.networkComparison`,
[EyringKramer/Frozen/Thm/Multiwell/Spectral/NetworkComparison.lean][network-comparison]

Saddle neighborhoods at level $h$ exist. For every such choice, there are local box
conductances $\kappa_\varepsilon(e)$ for all $\varepsilon \in (0,1]$ and all edges $e$.
The resulting grounded Laplacian is symmetric, the free cluster masses are positive, and the
pencil determinant has $|I|$ real roots counted with multiplicity. Write
$\nu_k^{\mathrm{net}}(\varepsilon)$ for the $k$-th ordered root. There are $c,C \gt 0$ and
$0 \lt \varepsilon_0 \le 1$ such that for every $\varepsilon \le \varepsilon_0$ and every
$1 \le k \le n_h$,

$$
\left|\frac{\lambda_k(\varepsilon)}{\nu_k^{\mathrm{net}}(\varepsilon)}-1\right|
  \le C e^{-c/\varepsilon}, \qquad
C^{-1}s_\varepsilon \le \nu_k^{\mathrm{net}}(\varepsilon) \le C s_\varepsilon.
$$

<details><summary>Lean statement</summary>

```lean
theorem networkComparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  Nonempty (SaddleNeighborhoods A h) ∧ ∀ N : SaddleNeighborhoods A h,
    ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
        (hm : ∀ ε : Ioc (0 : ℝ) 1, ∀ v : I,
          0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
        (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
        (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε))
          (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)).roots.card =
            Fintype.card I),
      (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ k : Fin Vh.card,
          let netValue := pencilEigenvalue (groundedLaplacian G D (κ ε))
            (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
            (hsym ε) (hm ε) (hroots ε) ⟨k.val, lt_of_lt_of_le k.isLt
              (by simpa only [Finset.card_univ] using
                (Finset.card_le_card (Finset.subset_univ Vh)))⟩
          |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ / netValue - 1| ≤
            C * Real.exp (-c / ε) ∧
          C⁻¹ * Real.exp (-(L.H - h) / ε) ≤ netValue ∧
          netValue ≤ C * Real.exp (-(L.H - h) / ε)
```

</details>

#### countAndGap

**Count and gap for the continuum min–max values.** `EyringKramer.Multiwell.Spectral.countAndGap`,
[EyringKramer/Frozen/Thm/Multiwell/Spectral/CountAndGap.lean][count-and-gap]

Choose a lowest reference minimum in every cluster of $\mathcal V$ and let $J$ be the resulting
fast barrier. For every $\eta \gt 0$ there is $C \gt 0$ such that for all
$\varepsilon \in (0,1]$,

$$
C^{-1}e^{-(J+\eta)/\varepsilon}
  \le \lambda_{n_h+1}(\varepsilon) \le C e^{-(J-\eta)/\varepsilon}.
$$

In particular $\lim_{\varepsilon\to 0^+}\varepsilon\log\lambda_{n_h+1}(\varepsilon)=-J$.
For every $0 \lt \delta \lt H-h-J$ there is $0 \lt \varepsilon_0 \le 1$ such that for all
$\varepsilon \le \varepsilon_0$, the first $n_h$ min–max values are at or below
$e^{-(H-h-\delta)/\varepsilon}$ and $\lambda_{n_h+1}(\varepsilon)$ is strictly above it.

<details><summary>Lean statement</summary>

```lean
theorem countAndGap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) :
  let nh := (slowVertices G A D h).card
  let J := fastBarrier G A D hD hne h ref href
  (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
    C⁻¹ * Real.exp (-(J + η) / ε) ≤ minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ∧
    minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ≤ C * Real.exp (-(J - η) / ε)) ∧
  Tendsto (fun ε : Ioc (0 : ℝ) 1 =>
    (ε : ℝ) * Real.log (minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩))
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-J)) ∧
  (∀ δ ∈ Ioo (0 : ℝ) (L.H - h - J), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∀ k : ℕ+, (k : ℕ) ≤ nh → minmaxValue A D ε k ≤
        Real.exp (-(L.H - h - δ) / ε)) ∧
      Real.exp (-(L.H - h - δ) / ε) <
        minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩)
```

</details>

#### spectralExpansion

**Slow min–max expansions and first correction.**
`EyringKramer.Multiwell.Spectral.spectralExpansion`,
[EyringKramer/Frozen/Thm/Multiwell/Spectral/SpectralExpansion.lean][spectral-expansion]

Let $C_0 = \mathsf L(g)$ for the leading conductance factors $g_e$ and
$M_0 = \mathrm{diag}(M^{(0)}(v))$ on $I$. The relay block of $C_0$ is invertible, its Schur
complement $S_0$ on $V_h$ is symmetric, and the leading masses on $V_h$ are positive. Write
$M_0^{(h)}$ for the restriction of $M_0$ to $V_h$. The reduced pencil $S_0 - t\ M_0^{(h)}$
has $n_h$ real roots counted with multiplicity. The Hessians at all minima are positive definite
and there is a saddle frame and a corrector sequence for each edge. With the resulting saddle and
mass coefficients, set
$C_n = \mathsf L((g_e b_n(e))_e)$ and $M_n = \mathrm{diag}(M^{(n)}(v))$ on $I$.

For each $1 \le k \le n_h$, the $k$-th ordered root $\nu_0(k)$ satisfies

$$
\frac{\lambda_k(\varepsilon)}{s_\varepsilon} = \nu_0(k) + O(\varepsilon).
$$

If $\nu_0(k)$ is simple, there is a reduced eigenvector $\phi$ with
$S_0\phi = \nu_0(k)M_0^{(h)}\phi$ and $\sum_{v\in V_h}M^{(0)}(v)\phi(v)^2 = 1$.
With $\psi_0$ the Kron extension of this $\phi$ for $C_0$, the normalized
`EigenvalueRecursion` from $\nu_0(k),\psi_0$ has a unique pair of coefficient sequences
$(\nu_n),(\psi_n)$. For every $N \in \mathbb N$,

$$
\frac{\lambda_k(\varepsilon)}{s_\varepsilon}
  = \sum_{n=0}^N \nu_n\varepsilon^n + O(\varepsilon^{N+1}).
$$

In the simple case, $\nu_0(k) \gt 0$ and the first relative correction is

$$
\frac{\nu_1}{\nu_0(k)} = \sum_{e\in\mathcal E} \omega_e b_1(e) -
  \sum_{v\in V_h} \pi_v\frac{M^{(1)}(v)}{M^{(0)}(v)},
$$

where $\omega_e$ is the energy share for $\nu_0(k),\psi_0$ and $\pi_v$ is the mass share
for $\phi$. Both families are nonnegative and each sums to $1$.

<details><summary>Lean statement</summary>

```lean
theorem spectralExpansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  let Vr := relayVertices G A D h
  let g₀ := fun e : ↥G.E => saddleLeading e.val
  let C₀ := groundedLaplacian G D g₀
  let M₀ := fun v : I =>
    clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property)
  ∃ (hR : IsUnit (C₀.submatrix (fun v : ↥Vr => v.val) (fun v : ↥Vr => v.val)).det)
      (hM : ∀ v : ↥Vh, 0 < M₀ v.val)
      (hsym : (kronReduction G A D h C₀ hR).IsSymm)
      (hroots : (pencilPolynomial (kronReduction G A D h C₀ hR)
        (fun v : ↥Vh => M₀ v.val)).roots.card = Fintype.card ↥Vh)
      (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
      (F : ∀ e : ↥G.E, SaddleFrame e.val)
      (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
      (hp : ∀ e : ↥G.E, IsCorrectorSeq (F e).data (p e)),
    let S₀ := kronReduction G A D h C₀ hR
    let ν₀ := fun k : Fin Vh.card =>
      pencilEigenvalue S₀ (fun v => M₀ v.val) hsym hM hroots
      ⟨k.val, by simpa only [Fintype.card_coe] using k.isLt⟩
    let b := fun (e : ↥G.E) (n : ℕ) => capCoeff (F e).data (p e) (hp e) n
    let C := fun n => groundedLaplacian G D (fun e => g₀ e * b e n)
    let M := fun n => Matrix.diagonal fun v : I =>
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n
    (∀ k : Fin Vh.card, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
          Real.exp (-(L.H - h) / ε) - ν₀ k| ≤ R * (ε : ℝ)) ∧
    ∀ k : Fin Vh.card,
      (∀ j : Fin Vh.card, ν₀ j = ν₀ k → j = k) →
      ∃ (φ : ↥Vh → ℝ) (ν : ℕ → ℝ) (ψ : ℕ → I → ℝ),
        (∑ v : ↥Vh, M₀ v.val * φ v ^ 2) = 1 ∧
        S₀ *ᵥ φ = ν₀ k • (fun v : ↥Vh => M₀ v.val * φ v) ∧
        EigenvalueRecursion C M (ν₀ k) (kronExtension G A D h C₀ hR φ) ν ψ ∧
        (∀ ν' ψ', EigenvalueRecursion C M (ν₀ k)
          (kronExtension G A D h C₀ hR φ) ν' ψ' → ν' = ν ∧ ψ' = ψ) ∧
        (∀ N : ℕ, ∃ R ε₀ : ℝ, 0 < R ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ /
              Real.exp (-(L.H - h) / ε) -
                ∑ n ∈ Finset.range (N + 1), ν n * (ε : ℝ) ^ n| ≤
                  R * (ε : ℝ) ^ (N + 1)) ∧
        ∃ hν : 0 < ν₀ k,
          let ω := energyShare G D ⟨ν₀ k, hν⟩ (ψ 0)
          let π := massShare G A D h φ
          ν 1 / ν₀ k = (∑ e, ω e * b e 1) -
            ∑ v : ↥Vh, π v *
              clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q ∧
          (∀ e, 0 ≤ ω e) ∧ (∀ v, 0 ≤ π v) ∧
          (∑ e, ω e) = 1 ∧ (∑ v, π v) = 1
```

</details>

#### oneSlowWell

**Principal min–max value and the mean hitting time.**
`EyringKramer.Multiwell.Spectral.oneSlowWell`,
[EyringKramer/Frozen/Thm/Multiwell/Spectral/OneSlowWell.lean][one-slow-well]

Let $P$ be `ClusterStart G A` with starting cluster $u$ and target clusters $D$. Suppose
`PathCondition` holds and $V_h = \lbrace u\rbrace$. The absorbing set $B$ is a finite nonempty
union of pairwise disjoint closed minimum balls of positive radius, and there is a family
$T_\varepsilon$ of least nonnegative classical solutions of its exterior Poisson problem for
all $\varepsilon \in (0,1]$. For every compact $K \subseteq u$ there are $C,c \gt 0$ and
$0 \lt \varepsilon_0 \le 1$ such that

$$
|\lambda_1(\varepsilon) T_\varepsilon(x) - 1|
   \le C e^{-c/\varepsilon} \qquad (\varepsilon \le \varepsilon_0,\ x \in K).
$$

<details><summary>Lean statement</summary>

```lean
theorem oneSlowWell {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) :
  let B := absorbingSet P
  ∃ (hB : IsMinimumBallTarget U B)
      (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
          |minmaxValue A P.D ε 1 * T ε x - 1| ≤ C * Real.exp (-c / ε)
```

</details>

[spectral-defs]: EyringKramer/Frozen/Defs/Multiwell/Spectral
[spectral-thms]: EyringKramer/Frozen/Thm/Multiwell/Spectral
[DepthCondition]: EyringKramer/Frozen/Defs/Multiwell/Spectral/DepthCondition.lean
[DirichletGradient]: EyringKramer/Frozen/Defs/Multiwell/Spectral/DirichletGradient.lean
[EigenvalueRecursion]: EyringKramer/Frozen/Defs/Multiwell/Spectral/EigenvalueRecursion.lean
[EnergyShare]: EyringKramer/Frozen/Defs/Multiwell/Spectral/EnergyShare.lean
[FastBarrier]: EyringKramer/Frozen/Defs/Multiwell/Spectral/FastBarrier.lean
[FastMinima]: EyringKramer/Frozen/Defs/Multiwell/Spectral/FastMinima.lean
[KronExtension]: EyringKramer/Frozen/Defs/Multiwell/Spectral/KronExtension.lean
[KronReduction]: EyringKramer/Frozen/Defs/Multiwell/Spectral/KronReduction.lean
[MassShare]: EyringKramer/Frozen/Defs/Multiwell/Spectral/MassShare.lean
[MinmaxValue]: EyringKramer/Frozen/Defs/Multiwell/Spectral/MinmaxValue.lean
[PathCondition]: EyringKramer/Frozen/Defs/Multiwell/Spectral/PathCondition.lean
[PencilEigenvalue]: EyringKramer/Frozen/Defs/Multiwell/Spectral/PencilEigenvalue.lean
[PencilPolynomial]: EyringKramer/Frozen/Defs/Multiwell/Spectral/PencilPolynomial.lean
[RelayVertices]: EyringKramer/Frozen/Defs/Multiwell/Spectral/RelayVertices.lean
[SlowVertices]: EyringKramer/Frozen/Defs/Multiwell/Spectral/SlowVertices.lean
[TargetBarrier]: EyringKramer/Frozen/Defs/Multiwell/Spectral/TargetBarrier.lean
[network-comparison]: EyringKramer/Frozen/Thm/Multiwell/Spectral/NetworkComparison.lean
[count-and-gap]: EyringKramer/Frozen/Thm/Multiwell/Spectral/CountAndGap.lean
[spectral-expansion]: EyringKramer/Frozen/Thm/Multiwell/Spectral/SpectralExpansion.lean
[one-slow-well]: EyringKramer/Frozen/Thm/Multiwell/Spectral/OneSlowWell.lean

## Hierarchy of multiwell landscapes

The hierarchy applies to every [`MorsePotential`](#the-potential-and-the-common-height).
Its separating saddles can occur at different heights. At each separating height, the saddles
join components of the strict sublevel set into mergers. The mergers form a tree with the
minima as leaves. Descending through the mergers assigns each minimum a label height, and
its depth is that height minus its potential value. The initial minimum has infinite depth.

A finite set $D$ of minima specifies the closed balls on which the Dirichlet condition is
imposed. For small noise, the hierarchy compares the variational min–max values of this
Dirichlet form to a sorted list of roots from finite matrix pencils, scaled by the
corresponding depth factors. The comparison gives the count below a fixed threshold and
all-orders expansions of the scaled positive values, with the first correction determined
even for repeated leading roots. The second result describes how pinning deeper minima
affects a depth block, including what happens when minima of equal potential tie at a merger.
The continuum quantities here are the variational values of the weighted Dirichlet form.

### Hierarchy setting and definitions

Write $U$ for the smooth Morse potential on $\mathbb R^d$, $d \ge 1$, with the quadratic lower
bound and exterior confinement of `MorsePotential`. The hierarchy uses the unnormalized Gibbs
measure $\mu_\varepsilon(\mathrm dx)=e^{-U(x)/\varepsilon}\ \mathrm dx$ and noise
$\varepsilon \in (0,1]$. The new hierarchy definitions and theorems use the namespace
`EyringKramer.Multiwell.Hierarchy`.

#### Separating saddles and the merger tree

- [`IndexOnePoint`][hierarchy-index-one] consists of the critical points whose Hessian
  characteristic polynomial has exactly one negative root, counted with multiplicity.
- [`saddleGeometry`][hierarchy-geometry] gives $(e,\lambda,B)$ at an index-one point $z$.
  If $\Pi$ is the negative spectral projection of $H_z=D^2U(z)$, choose the first coordinate
  attaining the maximum of $\Pi_{ii}$. Then $e=\Pi e_i/\sqrt{\Pi_{ii}}$,
  $\lambda=-e^{\mathsf T}H_z e$, and $B=H_z+2\lambda ee^{\mathsf T}$.
- [`SeparatingEdge`][hierarchy-edge] $U\ z\ v\ w$ requires an index-one point $z$ and distinct
  components $v,w$ of $\lbrace U\lt U(z)\rbrace$. In every sufficiently small open ball about
  $z$, its intersection with that sublevel has exactly two components, both with $z$ in
  their closures. They lie in $v,w$ and contain initial segments of the negative and positive
  $e$ half-axes, respectively.
- [`IsSeparatingSaddle`][hierarchy-saddle] holds for $z$ if there is such an ordered edge at $z$.
- [`separatingSaddlePoint`][hierarchy-point] regards a separating saddle as an `IndexOnePoint`.
- [`Merger`][hierarchy-merger] consists of a height $H$ and a connected component containing
  an edge in the undirected multigraph of separating saddles at $H$. Its vertices are
  components of $\lbrace U\lt H\rbrace$, and adjacency is the existence of an edge in either
  orientation.
- [`Merger.children`][hierarchy-children] enumerates the vertices of that component as a
  finite set. Each child is a component of the strict sublevel at the merger height.
- [`Merger.edges`][hierarchy-edges] enumerates the separating saddles at $H$ incident to a
  child, with one edge per saddle even if several saddles have the same endpoints.
- [`minima`][hierarchy-minima] is the finite set of all local minima of $U$.

At the next separating height above a merger, or at $+\infty$ if there is none, there is a
unique component containing its children as exactly the components from the earlier height
that lie inside it. The minima in each child are either a singleton leaf or exactly the
minima below a unique lower merger. When there are at least two minima, a unique top merger
contains all of them below its children. With one minimum there are no mergers
([`mergerTree`][hierarchy-tree-thm]).

#### Labels, depths and absorbing minima

- [`LabellingChoices`][hierarchy-choices] stores an initial minimum, an inherited minimum for
  each merger, a representative minimum for each child, and a label in
  $\mathbb R\cup\lbrace+\infty\rbrace$ for each minimum.
- [`MergerLabelling`][hierarchy-labelling] restricts these choices to a traversal of every
  merger once in nonincreasing height order. Start with a global minimum labelled $+\infty$.
  At each merger, its inherited minimum is an already labelled minimum in one child and
  stays that child's representative. In each other child choose a lowest minimum and
  assign it the merger height. The pairs assigned by the traversal are exactly the graph
  of the resulting label function. All legal choices of the initial and new minima are
  realized ([`mergerLabellingDescending`][hierarchy-descending-thm]).
- [`depth`][hierarchy-depth] is the label height plus $-U(m)$, with $+\infty$ retained for the
  initial minimum.
- [`deeperMinima`][hierarchy-deeper] is the set of minima with depth strictly greater than
  a real cutoff $s$.
- [`MergerTie`][hierarchy-tie] at depth $s$ means a child representative distinct from the
  inherited minimum has depth $s$ and the same potential as the inherited minimum.
- [`tieCorrectedMinima`][hierarchy-corrected] starts with `deeperMinima` and removes the
  inherited minimum of every merger with such a tie at $s$.

#### The continuum Dirichlet form

- [`MinimumBallFamily`][hierarchy-balls] gives positive-radius, pairwise disjoint closed
  balls $A_m$ centered at the minima, with a uniformly positive Hessian on each ball.
  At a separating height $H$, a ball centered strictly below or above $H$ stays on that
  strict side. If $U(m)=H$, its intersection with $\lbrace U\le H\rbrace$ is $\lbrace m\rbrace$.
- [`minmaxValue`][hierarchy-minmax] $A\ D\ \varepsilon\ k$ for $k\ge 1$ is
  $\lambda_k^D(\varepsilon)$. It is the infimum over $k$-dimensional real subspaces of
  $L^2(\mu_\varepsilon)$ whose elements have a weak gradient in $L^2(\mu_\varepsilon)$ and
  vanish Lebesgue-a.e. on $\bigcup_{m\in D}A_m$. For each subspace take the supremum of
  $\varepsilon\int |g|^2\ \mathrm d\mu_\varepsilon/\int |f|^2\ \mathrm d\mu_\varepsilon$
  over its nonzero elements $f$ and their admissible weak gradients $g$.

#### Local saddle boxes and conductances

- [`localSaddleQuadratics`][hierarchy-quadratics] at $z$ are
  $Q_-=\lambda u^2/2$ and $Q_+=y^{\mathsf T}By/2$, where $u=(x-z)\cdot e$ and
  $y=x-z-ue$.
- [`LocalSaddleBox`][hierarchy-box] gives a radius parameter $r\gt0$ and a smooth
  nondecreasing profile $p\colon\mathbb R\to[0,1]$, equal to $\mathbf 1_{u\gt0}$ when
  $\lambda u^2/2\ge r/256$. On $Q_-\le4r$, $Q_+\le r$, the Taylor error relative to
  $U(z)-Q_-+Q_+$ is at most $(Q_-+Q_+)/8$. Where also $Q_-\ge r/256$, it requires
  $\mathrm{sign}(u)D_eU\le -(7/8)\lambda|u|$.
- [`LocalSaddleBox.domain`][hierarchy-domain] is the open box $N_z$ given by
  $Q_-\lt4r$ and $Q_+\lt r$.
- [`IsLocalSaddleConductance`][hierarchy-conductance] on $N_z$ means $q=p(u)+v$ a.e. there
  for some $v\in W_0^{1,2}(N_z)$, with $v$ minimizing the energy over that space and
  $\kappa$ equal to the attained value
  $\varepsilon\int_{N_z}|\nabla p(u)+\nabla v|^2 e^{-U/\varepsilon}\ \mathrm dx$.
- [`SaddleBoxFamily`][hierarchy-boxes] gives one fixed box for each separating saddle and
  a level $t(H)\lt H$ at each separating height. Every critical point below $H$ lies
  strictly below $t(H)$, as does each minimum ball centered strictly below $H$. The box
  closures at $H$ lie strictly above $t(H)$. All box closures are pairwise disjoint, avoid
  the closed minimum balls, and contain no other critical points. On each closure the outward
  derivative inequality above is also required wherever $Q_+\le9Q_-/7$ and $u\ne0$.

#### The pencils at a merger

For a merger $P$ of height $H$ and a pin set $D$, call a child pinned if it contains a minimum
in $D$. At a chosen available bottom $b$, the children are active, relays, or grounded. The
ground consists of the pinned children together with children of bottom strictly below $b$.

- [`childBottom`][hierarchy-bottom] $b_v$ is the infimum of $U$ over the local minima of
  the child $v$, attained by a lowest minimum.
- [`childMass`][hierarchy-mass] $m_v(\varepsilon)$ sums the unnormalized Gibbs masses of the
  closed balls $A_m$ for minima $m$ in $v$.
- [`thermalScale`][hierarchy-scale] is $K_t(\varepsilon)=\varepsilon^{d/2}e^{-t/\varepsilon}$.
- [`mergerLaplacian`][hierarchy-laplacian] forms the matrix on all children with one
  contribution per saddle $z$: add $g_z$ to both endpoint diagonal entries and $-g_z$
  to both off-diagonal entries joining the endpoints.
- [`availableBottoms`][hierarchy-bottoms] is the set of distinct bottoms of unpinned
  children.
- [`activeChildren`][hierarchy-active] at $b$ are the unpinned children with bottom $b$.
- [`relayChildren`][hierarchy-relays] at $b$ are the unpinned children with bottom strictly
  above $b$.
- [`reducedStiffness`][hierarchy-stiffness] for the Laplacian $C$ at $b$ is the Schur
  complement $S=C_{aa}-C_{ar}C_{rr}^{-1}C_{ra}$, where $a$ and $r$ index active children
  and relays. Its input includes invertibility of $C_{rr}$. Ground rows and columns are
  absent from this formula.
- [`harmonicExtension`][hierarchy-extension] is the matrix $T$ extending active data to
  all children by the identity on the active set, $-C_{rr}^{-1}C_{ra}$ on the relays,
  and zero on the ground, with the same invertibility requirement.
- [`childMassCoeff`][hierarchy-coeff] $M_j(v)$ sums, over minima $m$ in $v$ with $U(m)=b_v$,
  the coefficient $a_j(m)$ from [`massCoeff`](EyringKramer/Frozen/Defs/MassCoeff.lean)
  multiplied by $(2\pi)^{d/2}/\sqrt{\det D^2U(m)}$. It takes proofs of positive definiteness
  of the Hessians at the minima.
- [`firstSplitting`][hierarchy-splitting] is the matrix
  $(TV)^{\mathsf T} C_1(TV)-\mu V^{\mathsf T}\mathrm{diag}(M_1)V$.
  In the leading pencil the theorem uses it with an eigenspace basis $V$ for $\mu$
  that is orthonormal for the leading mass inner product.
- [`pooledSpectrum`][hierarchy-pool] uses all mergers and the positive local conductances
  $\kappa_z$. It uses $g_z=\kappa_z/K_H(\varepsilon)$ and computes the multiset of
  positive real roots $\xi$ of $\det(S-X\ \mathrm{diag}(m_v(\varepsilon)/K_b(\varepsilon)))$
  for each available $b$, with masses indexed by active children. Each root contributes
  $e^{-(H-b)/\varepsilon}\xi$ with its multiplicity. Sort these contributions in increasing
  order and prepend one zero exactly when $D=\emptyset$. The definition takes a complete
  finite set of mergers, proofs that the conductances are positive and attained, and
  invertibility of each relay block.

[hierarchy-index-one]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/IndexOnePoint.lean
[hierarchy-geometry]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/SaddleGeometry.lean
[hierarchy-edge]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/SeparatingEdge.lean
[hierarchy-saddle]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/IsSeparatingSaddle.lean
[hierarchy-point]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/SeparatingSaddlePoint.lean
[hierarchy-merger]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/Merger.lean
[hierarchy-children]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MergerChildren.lean
[hierarchy-edges]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MergerEdges.lean
[hierarchy-minima]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/Minima.lean
[hierarchy-choices]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/LabellingChoices.lean
[hierarchy-labelling]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MergerLabelling.lean
[hierarchy-depth]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/Depth.lean
[hierarchy-deeper]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/DeeperMinima.lean
[hierarchy-tie]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MergerTie.lean
[hierarchy-corrected]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/TieCorrectedMinima.lean
[hierarchy-balls]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MinimumBallFamily.lean
[hierarchy-minmax]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MinmaxValue.lean
[hierarchy-quadratics]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/LocalSaddleQuadratics.lean
[hierarchy-box]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/LocalSaddleBox.lean
[hierarchy-domain]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/LocalSaddleBoxDomain.lean
[hierarchy-conductance]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/IsLocalSaddleConductance.lean
[hierarchy-boxes]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/SaddleBoxFamily.lean
[hierarchy-bottom]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/ChildBottom.lean
[hierarchy-mass]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/ChildMass.lean
[hierarchy-scale]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/ThermalScale.lean
[hierarchy-laplacian]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/MergerLaplacian.lean
[hierarchy-bottoms]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/AvailableBottoms.lean
[hierarchy-active]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/ActiveChildren.lean
[hierarchy-relays]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/RelayChildren.lean
[hierarchy-stiffness]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/ReducedStiffness.lean
[hierarchy-extension]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/HarmonicExtension.lean
[hierarchy-coeff]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/ChildMassCoeff.lean
[hierarchy-splitting]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/FirstSplitting.lean
[hierarchy-pool]: EyringKramer/Frozen/Defs/Multiwell/Hierarchy/PooledSpectrum.lean

### Hierarchy main theorems

Let $n$ be the number of minima. Use one-based indices for continuum values and for entries
of sorted lists in the statements below.

#### globalComparison

**Uniform comparison, count and expansions for all pin sets.**
`EyringKramer.Multiwell.Hierarchy.globalComparison`,
[EyringKramer/Frozen/Thm/Multiwell/Hierarchy/GlobalComparison.lean][hierarchy-global-thm]

Minimum-ball families exist. For every such family $A$ there are a complete finite set of
mergers, a merger labelling and a saddle-box family. For every such box family, one can
choose positive minimizing conductances for all separating saddles and noise values, and all
relay blocks are invertible for every pin set, merger, available bottom and noise value.
Write $\Lambda^D$ for the resulting sorted physical list. If $n\ge2$, a merger with all
minima below its children exists. There are $\delta,\varepsilon_0,C,c\gt0$ with
$\varepsilon_0\le1$ that work throughout the comparison window
$0\lt\varepsilon\le\varepsilon_0$.

- For every $D$, $\lambda_k^D\lt\delta$ exactly when $k\le n-|D|$, and $\Lambda^D$ has
  length $n-|D|$.
  For each index of this list,
  $|\lambda_k^D-\Lambda_k^D|\le Ce^{-c/\varepsilon}\Lambda_k^D$, and
  $\lambda_k^D\gt0$ if $\Lambda_k^D\gt0$.
- For every $D$, a root from strictly larger $s=H-b$ gives a strictly smaller contribution
  than any positive root from a smaller $s$.
- For $D=\emptyset$, $\lambda_1^\emptyset=0$ and $\lambda_k^\emptyset\gt0$ for $k\gt1$.
  The constant one is admissible, and an admissible function has zero weak gradient
  exactly when it is constant a.e. for $\mu_\varepsilon$. If $n=1$, the merger set is
  empty and $\Lambda^\emptyset=[0]$.
- If $n\ge2$, at any merger with all minima below its children, use
  the full Laplacian with physical weights $\kappa_z$ and all physical child masses.
  Its sorted real root list has the same length as the list given by zero and the sorted
  positive physical contributions of that merger. These lists agree entrywise up to
  relative error $Ce^{-c/\varepsilon}$ measured against the latter list. Replacing the
  merger's contributions and the zero with the full-pencil roots, then pooling and sorting
  with the other mergers, gives a list of length $n$ with the same relative error bound
  for the unpinned min–max values, measured against this replacement list.
- For every labelling and every real $s$, the unpinned pool has as many positive roots
  at $s=H-b$ as there are minima of depth $s$.

There are positive-definiteness proofs for the minimum Hessians and corrector data for every
separating saddle, given by `saddleGeometry` and the Taylor jets. Corrector sequences exist.
For every such choice, let $a_j(m)$ and $\beta_j(z)$ be the coefficients from
`massCoeff` and `capCoeff`.
They start at $1$. Write $G(x;C)$ for `laplaceTerm`. Then
$a_1(m)=G(m;D^2U(m)^{-1})$. At each separating saddle $z$, there exists an orthonormal
eigenbasis $(w_i)$ of $B$ with positive eigenvalues $\gamma_i$. For every such basis put
$F_{ij}=\tfrac12 D^3U(z)[e,w_i,w_j]$. Then $\beta_1(z)=G(z;B^{-1})-R_z$, where

$$
R_z=\lambda^{-1}\Bigl(\sum_i F_{ii}/\gamma_i\Bigr)^2
 +\sum_i\frac{2F_{ii}^2}{\gamma_i^2(\lambda+2\gamma_i)}
 +\sum_{i\lt j}\frac{4F_{ij}^2}{\gamma_i\gamma_j(\lambda+\gamma_i+\gamma_j)}.
$$

Put $g_0(z)=(2\pi)^{d/2}\lambda/(2\pi\sqrt{|\det D^2U(z)|})$. Through every finite order $N$,
the expansions for the following three normalized quantities have coefficients as listed:

- $\kappa_z/K_{U(z)}$ has coefficients $g_0(z)\beta_j(z)$.
- $\mu_\varepsilon(A_m)/K_{U(m)}$ has coefficients
  $(2\pi)^{d/2}a_j(m)/\sqrt{\det D^2U(m)}$.
- $m_v/K_{b_v}$ has coefficients $M_j(v)$ from `childMassCoeff`.

For each $N$ there are $C_N\gt0$ and $0\lt\varepsilon_N\le1$ such that for every
$0\lt\varepsilon\le\varepsilon_N$ the remainders are bounded by $C_N\varepsilon^{N+1}$
for all separating saddles, minima and merger children.

Form $C_j$ using the weights $g_0(z)\beta_j(z)$. The leading relay blocks are invertible.
At each $D,P,b$, use $C_0$ to form the leading reduced stiffness $S_0$ and extension $T_0$.
For each distinct positive leading root $\mu$ of the pencil with stiffness $S_0$ and active
masses $M_0(v)$, there is a basis $V$ of the solutions
$S_0\phi=\mu\ \mathrm{diag}(M_0)\phi$, orthonormal for the leading mass inner product
and with column count equal to the root multiplicity.
The roots $\tau$ of the first splitting matrix with $T_0,C_1,M_1,\mu,V$ and identity mass,
counted with multiplicity, are independent of this basis choice.

For each $D$, collect the triples $(s,\mu,\tau)$ with $s=H-b$ over the mergers, available
bottoms, positive leading roots and their splitting roots. For every
$0\lt\varepsilon\le\varepsilon_0$ their depth multiset is the depth multiset of the
positive root pool for $D$. Order the triples by decreasing $s$, then increasing $\mu$,
then increasing $\tau$. There is one family of coefficient sequences $\nu_{D,k,j}$ with
$\nu_{D,k,0}=\mu\gt0$ and $\nu_{D,k,1}=\tau$ at the $k$-th triple for each $D$.
For every truncation order $N$ there are $C_N\gt0$ and $0\lt\varepsilon_N\le\varepsilon_0$
such that for every $D$, every triple index $k$ and every $0\lt\varepsilon\le\varepsilon_N$,

$$
e^{s/\varepsilon}\lambda^D_{k+\mathbf 1_{D=\emptyset}}(\varepsilon)
 = \sum_{j=0}^N\nu_{D,k,j}\varepsilon^j + R_{D,k,N}(\varepsilon),
$$

with $|R_{D,k,N}(\varepsilon)|\le C_N\varepsilon^{N+1}$.

<details><summary>Lean statement</summary>

```lean
theorem globalComparison {d : ℕ} (U : MorsePotential d) :
  Nonempty (MinimumBallFamily U) ∧ ∀ A : MinimumBallFamily U,
  let Noise := Ioc (0 : ℝ) 1
  let Pins := Finset ↥(minima U)
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  let n := (minima U).card
  let value := fun (D : Pins) (ε : Noise) (k : ℕ+) =>
    minmaxValue A D ε k
  let zeroSlot := fun (D : Pins) => if D = ∅ then 1 else 0
  ∃ (Pset : Finset (Merger U)) (complete : ∀ P, P ∈ Pset),
    Nonempty (MergerLabelling U) ∧ Nonempty (SaddleBoxFamily A) ∧
    ∀ B : SaddleBoxFamily A,

    ∃ (κ : Noise → Saddle → ℝ),
      ∃ (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z),
      let C := fun (ε : Noise) (P : Merger U) =>
        mergerLaplacian P (fun z => κ ε z.val / thermalScale d P.val.1 ε)
      ∃ (hR : ∀ (ε : Noise) (D : Pins) (P : Merger U)
          (b : ↥(availableBottoms D P)),
          IsUnit ((C ε P).submatrix
            (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
        let roots := fun (ε : Noise) (D : Pins) (P : Merger U)
            (b : ↥(availableBottoms D P)) =>
          (Spectral.pencilPolynomial (reducedStiffness D P b (C ε P) (hR ε D P b))
            (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots

        let pool := fun (ps : Finset (Merger U)) (ε : Noise) (D : Pins) =>
          ps.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
            ((roots ε D P b).filter (0 < ·)).map fun ν => (P.val.1 - b.val, ν)
        let Λ := fun (ε : Noise) (D : Pins) =>
          pooledSpectrum B D ε Pset complete (κ ε) (hκ ε) (hR ε D)
        ∃ δ ε₀ Ccmp c : ℝ, 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
          (∀ D : Pins, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            (∀ k : ℕ+, value D ε k < δ ↔ (k : ℕ) ≤ n - D.card) ∧
            (Λ ε D).length = n - D.card ∧
            (∀ k : Fin (Λ ε D).length,
              let L := (Λ ε D).get k
              |value D ε ⟨k.val + 1, Nat.succ_pos _⟩ - L| ≤ Ccmp * Real.exp (-c / ε) * L ∧
              (0 < L → 0 < value D ε ⟨k.val + 1, Nat.succ_pos _⟩)) ∧
            (∀ x ∈ pool Pset ε D, ∀ y ∈ pool Pset ε D, y.1 < x.1 →
              Real.exp (-x.1 / ε) * x.2 < Real.exp (-y.1 / ε) * y.2)) ∧
          (2 ≤ n →
            ∃ P : Merger U, ∀ m : ↥(minima U), ∃ v ∈ P.children, m.val ∈ v) ∧
          (∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
            value ∅ ε 1 = 0 ∧ (∀ k : ℕ+, 1 < k → 0 < value ∅ ε k) ∧
            (∃ f : Lp ℝ 2 μ,
              Spectral.DirichletGradient U ε ∅ f 0 ∧ ∀ᵐ x ∂μ, f x = 1) ∧
            (∀ (f : Lp ℝ 2 μ) (g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ),
              Spectral.DirichletGradient U ε ∅ f g →
                (g = 0 ↔ ∃ a : ℝ, ∀ᵐ x ∂μ, f x = a)) ∧
            (n = 1 → Pset = ∅ ∧ Λ ε ∅ = [0]) ∧
            (∀ P : Merger U, 2 ≤ n →
              (∀ m : ↥(minima U), ∃ v ∈ P.children, m.val ∈ v) →
                let full := (Spectral.pencilPolynomial
                  (mergerLaplacian P (fun z => κ ε z.val)) (fun v => childMass A P v ε)).roots
                let fullList := full.sort
                let grouped := 0 :: ((pool {P} ε ∅).map
                  fun (s, ν) => Real.exp (-s / ε) * ν).sort
                (∃ h : grouped.length = fullList.length, ∀ k : Fin grouped.length,
                  |fullList.get ⟨k.val, h ▸ k.isLt⟩ - grouped.get k| ≤
                    Ccmp * Real.exp (-c / ε) * grouped.get k) ∧
                let other := (pool (Pset.erase P) ε ∅).map
                  fun (s, ν) => Real.exp (-s / ε) * ν
                let topList := (full + other).sort
                topList.length = n ∧
                ∀ k : Fin topList.length,
                  |value ∅ ε ⟨k.val + 1, Nat.succ_pos _⟩ - topList.get k| ≤
                    Ccmp * Real.exp (-c / ε) * topList.get k)) ∧
          (∀ M : MergerLabelling U, ∀ s : ℝ, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            ((pool Pset ε ∅).filter fun x => x.1 = s).card =
              (Finset.univ.filter fun m : ↥(minima U) =>
                depth M m = (s : WithTop ℝ)).card) ∧
          ∃ (Q : ∀ m : ↥(minima U), (hessianMatrix U.U U.smooth m.val).PosDef)
            (F : Saddle → CorrectorData d),
            let geom := fun z : Saddle => saddleGeometry (separatingSaddlePoint z)
            (∀ z, (F z).e = (geom z).1 ∧ (F z).lam = (geom z).2.1 ∧
              (F z).S = (geom z).2.2 ∧ (F z).P = jet U.U U.smooth z.val) ∧
            (∃ p : Saddle → ℕ → MvPolynomial (Fin d) ℝ, ∀ z, IsCorrectorSeq (F z) (p z)) ∧
            ∀ (p : Saddle → ℕ → MvPolynomial (Fin d) ℝ)
              (hp : ∀ z, IsCorrectorSeq (F z) (p z)),
            let a := fun (m : ↥(minima U)) j =>
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) j
            let β := fun z j => capCoeff (F z) (p z) (hp z) j
            let g₀ := fun z : Saddle => (2 * Real.pi) ^ ((d : ℝ) / 2) * (geom z).2.1 /
              (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)
            let Cj := fun (P : Merger U) j =>
              mergerLaplacian P (fun z => g₀ z.val * β z.val j)
            let Mj := fun (P : Merger U) (v : ↥P.children) j => childMassCoeff P v Q j
            (∀ m, a m 0 = 1 ∧ a m 1 =
              laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
            (∀ z, β z 0 = 1 ∧
              let Basis := OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))
              let isEigenbasis := fun (w : Basis) (γ : Fin d → ℝ) =>
                ∀ i, 0 < γ i ∧ (geom z).2.2 *ᵥ WithLp.ofLp (w i) = γ i • WithLp.ofLp (w i)
              (∃ w γ, isEigenbasis w γ) ∧
              ∀ w γ, isEigenbasis w γ →
                let lam := (geom z).2.1
                let Fij := fun i j =>
                  (1 / 2) * iteratedFDeriv ℝ 3 U.U z.val ![(geom z).1, w i, w j]
                let f₀ := ∑ i, Fij i i / γ i
                let Rz := f₀ ^ 2 / lam +
                  (∑ i, 2 * Fij i i ^ 2 / (γ i ^ 2 * (lam + 2 * γ i))) +
                  ∑ i, ∑ j, if i < j then
                    4 * Fij i j ^ 2 / (γ i * γ j * (lam + γ i + γ j)) else 0
                β z 1 = laplaceTerm U.U U.smooth z.val (geom z).2.2⁻¹ - Rz) ∧
            (∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ 1 ∧
              ∀ ε : Noise, (ε : ℝ) ≤ εn →
                let rem := Cn * (ε : ℝ) ^ (N + 1)
                (∀ z : Saddle, |κ ε z / thermalScale d (U.U z.val) ε -
                  g₀ z * (∑ j ∈ Finset.range (N + 1), β z j * (ε : ℝ) ^ j)| ≤ rem) ∧
                (∀ m : ↥(minima U),
                  let mass := ∫ x in Metric.closedBall m.val (A.radius m),
                    Real.exp (-U.U x / ε)
                  |mass / thermalScale d (U.U m.val) ε -
                    ((2 * Real.pi) ^ ((d : ℝ) / 2) /
                      Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
                      (∑ j ∈ Finset.range (N + 1), a m j * (ε : ℝ) ^ j)| ≤ rem) ∧
                (∀ (P : Merger U) (v : ↥P.children),
                  |childMass A P v ε / thermalScale d (childBottom P v) ε -
                    ∑ j ∈ Finset.range (N + 1), Mj P v j * (ε : ℝ) ^ j| ≤ rem)) ∧
            ∃ (hR₀ : ∀ (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)),
                IsUnit ((Cj P 0).submatrix
                  (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
              let S₀ := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)) =>
                reducedStiffness D P b (Cj P 0) (hR₀ D P b)
              let mass := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  j (v : ↥(activeChildren D P b)) => Mj P v.val j
              let lead := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P)) =>
                ((Spectral.pencilPolynomial (S₀ D P b) (mass D P b 0)).roots).filter (0 < ·)
              let Cols := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset) => Fin ((lead D P b).count μ.val)
              let isBasis := fun (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset)
                  (W : Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ) =>
                let M₀ := Matrix.diagonal (mass D P b 0)
                let eig := fun φ => S₀ D P b *ᵥ φ = μ.val • (M₀ *ᵥ φ)
                Wᵀ * M₀ * W = 1 ∧
                (∀ j, eig (fun v => W v j)) ∧
                ∀ φ, eig φ → φ ∈ Submodule.span ℝ (Set.range fun j v => W v j)
              let splitRoots := fun (D : Pins) (P : Merger U)
                  (b : ↥(availableBottoms D P)) (μ : ↥(lead D P b).toFinset)
                  (W : Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ) =>
                let T₀ := harmonicExtension D P b (Cj P 0) (hR₀ D P b)
                let B₁ := firstSplitting T₀ (Cj P 1) (mass D P b 1) μ.val W
                (Spectral.pencilPolynomial B₁ (fun _ => 1)).roots
              ∃ (V : ∀ (D : Pins) (P : Merger U) (b : ↥(availableBottoms D P))
                  (μ : ↥(lead D P b).toFinset),
                  Matrix ↥(activeChildren D P b) (Cols D P b μ) ℝ),
                (∀ D P b μ, isBasis D P b μ (V D P b μ)) ∧
                (∀ D P b μ W, isBasis D P b μ W →
                  splitRoots D P b μ W = splitRoots D P b μ (V D P b μ)) ∧
                let triples := fun (D : Pins) => Pset.val.bind fun P =>
                  (availableBottoms D P).attach.val.bind fun b =>
                    ((lead D P b).toFinset.attach.val.bind fun μ =>
                      (splitRoots D P b μ (V D P b μ)).map fun τ => (P.val.1 - b.val, μ.val, τ))
                let ordered := fun (D : Pins) =>
                  (((triples D).map fun (s, μ, τ) => toLex (-s, toLex (μ, τ))).sort).map
                    fun t => (-(ofLex t).1, (ofLex (ofLex t).2).1, (ofLex (ofLex t).2).2)
                (∀ D : Pins, ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                  (pool Pset ε D).map Prod.fst = (triples D).map Prod.fst) ∧
                ∃ ν : (D : Pins) → Fin (ordered D).length → ℕ → ℝ,
                  (∀ D k, let t := (ordered D).get k
                    0 < ν D k 0 ∧ ν D k 0 = t.2.1 ∧ ν D k 1 = t.2.2) ∧
                  ∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ ε₀ ∧
                    ∀ (D : Pins) (k : Fin (ordered D).length) (ε : Noise), (ε : ℝ) ≤ εn →
                      let s := ((ordered D).get k).1
                      let i := k.val + zeroSlot D
                      |Real.exp (s / ε) * value D ε ⟨i + 1, Nat.succ_pos _⟩ -
                        ∑ j ∈ Finset.range (N + 1), ν D k j * (ε : ℝ) ^ j| ≤
                          Cn * (ε : ℝ) ^ (N + 1)
```

</details>

#### absorptionAndTies

**Absorption at a given depth and the effect of tied minima.**
`EyringKramer.Multiwell.Hierarchy.absorptionAndTies`,
[EyringKramer/Frozen/Thm/Multiwell/Hierarchy/AbsorptionAndTies.lean][hierarchy-absorption-thm]

Fix a potential, a minimum-ball family and a merger labelling. Saddle-box families exist.
For every such family there are a complete merger set and positive minimizing conductances
for every separating saddle and every noise value. All relay blocks are invertible for
every noise value, pin set, merger and available bottom. One set of constants
$C,c,\varepsilon_0\gt0$ with $\varepsilon_0\le1$ serves for the pooled comparison, the
corrected-pin comparison and the embedding estimates below.

At any real depth $s$ attained by a labelled minimum, let $D$ be `deeperMinima M s` and
$D'$ be `tieCorrectedMinima M s`, where `M` is the labelling. Set $\ell=|D|$ and
$r=|D\setminus D'|$, and let $q$ count the minima of depth $s$. For each noise value, the
depth block is the sorted list of positive pencil roots for $D$ pooled over pairs $(P,b)$
with $H-b=s$.

The following condition is equivalent to the absence of a merger tie at $s$.
There exist $C_s,c_s\gt0$ and $0\lt\varepsilon_s\le1$ such that for every
$1\le j\le q$ and $0\lt\varepsilon\le\varepsilon_s$,

$$
|\lambda_j^D-\lambda_{\ell+j}^{\emptyset}|
   \le C_s e^{-c_s/\varepsilon}\lambda_{\ell+j}^{\emptyset}.
$$

For each $0\lt\varepsilon\le\varepsilon_0$ the depth block has length $q$. For every
$1\le j\le q$, if $y_j$ is its $j$-th root times $e^{-s/\varepsilon}$, then
$|\lambda_j^D-y_j|\le Ce^{-c/\varepsilon}y_j$.

For every merger tied at $s$, the potential $b=U(m_\ast)$ of the inherited minimum is an
available bottom for both $D$ and the singleton pin set $\lbrace m_\ast\rbrace$. Here
$H-b=s$. Both pin sets give the same active and relay children and the same real root
multiset for every noise value. For each $0\lt\varepsilon\le\varepsilon_0$ there is an
order-preserving embedding of the sorted positive singleton-pin roots into the depth
block. It matches equal roots, with the preceding comparison estimate at each
embedded index.

With the corrected pin set, for every $1\le j\le q$ and $0\lt\varepsilon\le\varepsilon_0$,

$$
|\lambda_{r+j}^{D'}-\lambda_{\ell+j}^{\emptyset}|
   \le Ce^{-c/\varepsilon}\lambda_{\ell+j}^{\emptyset}.
$$

Finally, at any merger and any bottom $b$ available with no pins, pin all minima of
potential strictly below $b$. The bottom remains available. The active and relay children
and the real root multiset at that merger and bottom coincide for the two pin sets at every
noise value. For each $0\lt\varepsilon\le\varepsilon_0$, the sorted positive roots admit
order-preserving embeddings into the first $n$ unpinned and the first $n-|D|$ pinned indices,
where $D$ now denotes these lower-potential minima. Each corresponding min–max value differs
from the matched root times $e^{-(H-b)/\varepsilon}$ by relative error at most
$Ce^{-c/\varepsilon}$, measured against the scaled root.

<details><summary>Lean statement</summary>

```lean
theorem absorptionAndTies {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (M : MergerLabelling U) :
  Nonempty (SaddleBoxFamily A) ∧ ∀ B : SaddleBoxFamily A,
  let Noise := Ioc (0 : ℝ) 1
  let Pins := Finset ↥(minima U)
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  let n := (minima U).card
  let value := fun (D : Pins) (ε : Noise) (k : ℕ+) =>
    minmaxValue A D ε k

    ∃ Pset : Finset (Merger U), (∀ P, P ∈ Pset) ∧
    ∃ (κ : Noise → Saddle → ℝ),
      (∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) ∧
      let C := fun (ε : Noise) (P : Merger U) =>
        mergerLaplacian P (fun z => κ ε z.val / thermalScale d P.val.1 ε)
      ∃ (hR : ∀ (ε : Noise) (D : Pins) (P : Merger U)
          (b : ↥(availableBottoms D P)),
          IsUnit ((C ε P).submatrix
            (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
        let roots := fun (ε : Noise) (D : Pins) (P : Merger U)
            (b : ↥(availableBottoms D P)) =>
          (Spectral.pencilPolynomial (reducedStiffness D P b (C ε P) (hR ε D P b))
            (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots

        ∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
        (∀ s : ℝ, (∃ m, depth M m = (s : WithTop ℝ)) →
          let D := deeperMinima M s
          let D' := tieCorrectedMinima M s
          let l := D.card
          let q := (Finset.univ.filter fun m : ↥(minima U) =>
            depth M m = (s : WithTop ℝ)).card
          let r := (D \ D').card
          let block := fun ε : Noise => (Pset.val.bind fun P =>
            ((availableBottoms D P).attach.filter (fun b => P.val.1 - b.val = s)).val.bind
              fun b => (roots ε D P b).filter (0 < ·)).sort
          ((∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
            ∀ (j : Fin q) (ε : Noise), (ε : ℝ) ≤ ε₀ →
              let full := value ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
              |value D ε ⟨j.val + 1, Nat.succ_pos _⟩ - full| ≤
                Ccmp * Real.exp (-c / ε) * full) ↔ ¬ ∃ P, MergerTie M s P) ∧
          (∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            ∃ h : (block ε).length = q, ∀ j : Fin q,
              let y := Real.exp (-s / ε) * (block ε).get ⟨j.val, h.symm ▸ j.isLt⟩
              |value D ε ⟨j.val + 1, Nat.succ_pos _⟩ - y| ≤
                Ccmp * Real.exp (-c / ε) * y) ∧
          (∀ P, MergerTie M s P →
            ∃ (b : ↥(availableBottoms D P))
              (bpin : ↥(availableBottoms ({M.val.inherited P} : Pins) P)),
              b.val = U.U (M.val.inherited P).val ∧ bpin.val = b.val ∧
              activeChildren D P b = activeChildren {M.val.inherited P} P bpin ∧
              relayChildren D P b = relayChildren {M.val.inherited P} P bpin ∧
              P.val.1 - b.val = s ∧
              (∀ ε : Noise, roots ε D P b = roots ε {M.val.inherited P} P bpin) ∧
              ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                let L := ((roots ε {M.val.inherited P} P bpin).filter (0 < ·)).sort
                ∃ (h : (block ε).length = q) (i : Fin L.length ↪o Fin q),
                  ∀ k : Fin L.length,
                    let x := L.get k
                    let y := Real.exp (-s / ε) * x
                    x = (block ε).get ⟨(i k).val, h.symm ▸ (i k).isLt⟩ ∧
                    |value D ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y) ∧
          ∀ (j : Fin q) (ε : Noise), (ε : ℝ) ≤ ε₀ →
            let full := value ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
            |value D' ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - full| ≤
              Ccmp * Real.exp (-c / ε) * full) ∧
        ∀ (P : Merger U) (b : ↥(availableBottoms ∅ P)),
          let D := (Finset.univ : Pins).filter fun m => U.U m.val < b.val
          ∃ bD : ↥(availableBottoms D P), bD.val = b.val ∧
            activeChildren D P bD = activeChildren ∅ P b ∧
            relayChildren D P bD = relayChildren ∅ P b ∧
            (∀ ε : Noise, roots ε D P bD = roots ε ∅ P b) ∧
            ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                let L := ((roots ε ∅ P b).filter (0 < ·)).sort
                ∃ (i : Fin L.length ↪o Fin n) (j : Fin L.length ↪o Fin (n - D.card)),
                  ∀ k : Fin L.length,
                    let x := L.get k
                    let y := Real.exp (-(P.val.1 - b.val) / ε) * x
                    |value ∅ ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y ∧
                    |value D ε ⟨(j k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y
```

</details>

### Supporting hierarchy results

- [`saddleSideIncidence`][hierarchy-incidence-thm] identifies both local descending sides at
  an index-one saddle and the sublevel components whose closures contain that saddle.
- [`mergerTree`][hierarchy-tree-thm] identifies closure adjacencies, assigns separating
  saddles to mergers, and gives the containment tree of mergers and minima.
- [`mergerLabellingDescending`][hierarchy-descending-thm] gives a unique labelling for each
  choice of a global lowest initial minimum and prescribed lowest-minimum picks, using
  those picks in children that lack the inherited minimum. It relates the descendant depths
  to the merger height and the child bottom.
- [`minimumBallRealization`][hierarchy-minimum-thm] realizes the minimum balls below a regular
  level with the same radii, leading masses given by the Hessian determinants, and equal
  Dirichlet min–max values for every pin set, noise and index.
- [`localSaddleConductance_existsUnique`][hierarchy-exists-thm] gives a positive attained
  conductance, uniqueness of its minimizer modulo a.e. equality, and the weak equation.
- [`saddleBoxRealization`][hierarchy-realization-thm] realizes the boxes at any separating
  saddle height using a potential with the same critical points and critical Hessians.
  It preserves the local energy and the attainable conductances.

[hierarchy-global-thm]: EyringKramer/Frozen/Thm/Multiwell/Hierarchy/GlobalComparison.lean
[hierarchy-absorption-thm]: EyringKramer/Frozen/Thm/Multiwell/Hierarchy/AbsorptionAndTies.lean
[hierarchy-incidence-thm]: EyringKramer/Frozen/Thm/Multiwell/Hierarchy/SaddleSideIncidence.lean
[hierarchy-tree-thm]: EyringKramer/Frozen/Thm/Multiwell/Hierarchy/MergerTree.lean
[hierarchy-descending-thm]:
  EyringKramer/Frozen/Thm/Multiwell/Hierarchy/MergerLabellingDescending.lean
[hierarchy-minimum-thm]: EyringKramer/Frozen/Thm/Multiwell/Hierarchy/MinimumBallRealization.lean
[hierarchy-exists-thm]:
  EyringKramer/Frozen/Thm/Multiwell/Hierarchy/LocalSaddleConductanceExistsUnique.lean
[hierarchy-realization-thm]: EyringKramer/Frozen/Thm/Multiwell/Hierarchy/SaddleBoxRealization.lean

## Palomar entries

Each config pairs a Challenge module with a Solution module. The Challenge copies the library
definitions verbatim and gives the exact statements of the selected theorems with `sorry` in place
of their proofs. The Solution publicly imports the modules that prove those theorems. Each cache
reset clears Lean's caches for generated auxiliary proofs and pattern matchers so the next copied
declaration elaborates as it did in its own library file.

Lake builds `RegistryEntries.Challenge.<Entry>` through `RegistryChallenges` and
`RegistryEntries.Solution.<Entry>` through `RegistrySolutions`. The theorem names keep their
`EyringKramer` namespace.

- [Two-well](palomar/two-well/comparator.json) checks `capacity_expansion` and
  `meanTime_expansion`. It has no supporting theorem holes. [Literature](#literature-two-well)
- [Tied-saddle network](palomar/tied-saddle-network/comparator.json) checks `meanTime_network`,
  `networkMeanTime_expansion`, `saddleConductance_expansion`, and `clusterMass_expansion`.
  It has no supporting theorem holes. [Literature](#literature-tied-saddle-network)
- [Slow spectrum](palomar/slow-spectrum/comparator.json) checks `networkComparison`,
  `countAndGap`, `spectralExpansion`, and `oneSlowWell`. It has no supporting theorem holes.
  [Literature](#literature-slow-spectrum)
- [Global comparison](palomar/global-comparison/comparator.json) checks `globalComparison`.
  Its supporting holes are `finite_critical_sublevel`, `finite_local_minima`, and
  `sublevel_component_minimum`. [Literature](#literature-global-comparison)
- [Absorption and ties](palomar/absorption-and-ties/comparator.json) checks `absorptionAndTies`.
  Its supporting holes are `finite_critical_sublevel`, `finite_local_minima`, and
  `sublevel_component_minimum`. [Literature](#literature-absorption-and-ties)

The configs list the fully qualified Lean names. The three supporting theorems establish
finiteness and minimum attainment for the definitions used in the two hierarchy entries.

After [building the library](#build), regenerate the entries with the first command or check that
the shipped files match the generator byte for byte with the second.

```sh
python3 scripts/palomar/generate.py --write
python3 scripts/palomar/generate.py --check
```

Run Comparator on Linux with [bubblewrap](https://github.com/containers/bubblewrap) installed
and unprivileged user namespaces enabled. Use the config path `palomar/<entry>/comparator.json`,
for example the two-well config below.

```sh
lake comparator --config palomar/two-well/comparator.json
```

The Comparator workflow runs one entry per hosted job, checking statement agreement, permitted
axioms and the default Lean kernel. The build workflow checks the generated files, frozen
statements, axioms and static guards. The kernel replay workflow checks the generated files and
runs the full guard suite, including fresh compilation and Lean kernel replay.

Solution exports measured about 1.1 GB per entry. The Comparator job checks for 24 GiB of
free disk after cleanup to accommodate the toolchain, dependencies, compiled modules and both
exports. Independent con-ron replay measured about 19 GB peak RAM, above the hosted runner's
16 GB. It runs separately on machines with sufficient memory.

## Relation to the literature

All results are proved directly from the generator and the Gibbs-weighted Dirichlet form of the
diffusion, using Poisson equations, capacities, min–max values and conductance–mass pencils. No
semiclassical analysis is used. The entries assume a smooth Morse potential with a quadratic
lower bound and exterior confinement; the hypotheses on saddles, depths and targets differ by
entry. The mean hitting time is defined through the generator's Poisson equation.

- **Two-well.** Reproves the leading capacity and mean hitting time laws of Bovier, Eckhoff,
  Gayrard and Klein. New: all-orders expansions of the capacity and of the mean hitting time
  for fixed smooth terminals, pointwise on compact subsets of the well and including equal well
  energies, with an explicit formula for the first correction in terms of the third and fourth
  derivatives of the potential at the minimum and the saddle. Earlier all-orders mean-time
  expansions follow from the spectral results of Helffer, Klein and Nier combined with those of
  Bovier, Gayrard and Klein, and require strictly separated depths.
- **Tied-saddle network.** New: an all-orders expansion of the mean hitting time from a cluster
  of wells through a network of saddles at a common height, uniform on compact sets, with an
  explicit first correction. Leading-order capacities and Markov chain limits for such networks
  are due to Avelin and Julin, Rezakhanlou and Seo, and Lee and Seo.
- **Slow spectrum.** Reproves Dirichlet versions of the leading small-eigenvalue laws and, for
  simple leading roots, of the all-orders expansions in the presence of ties.
- **Global comparison.** Reproves the leading and all-orders small-eigenvalue laws of Bovier,
  Gayrard and Klein and of Helffer, Klein and Nier, and tied expansions of the kind obtained by
  Michel. Extends them to Dirichlet conditions at chosen minima and to repeated leading roots.
- **Absorption and ties.** Compares the min–max values with and without Dirichlet conditions at
  minima, and characterizes when imposing them keeps an unpinned group of values.

### Literature: Two-well

Bovier, Eckhoff, Gayrard and Klein state a relative $O(\sqrt{\varepsilon}|\log\varepsilon|)$
error for the leading capacity and mean hitting time laws (Theorems 3.1–3.2), under their
standing $C^3$ regularity, confinement and nondegeneracy assumptions. The closed terminals or
target must stay a positive distance from the relevant gate saddles, uniformly in the noise.
The capacity estimate allows several saddles at the gate and requires each terminal to
contain a closed ball of radius at least $\varepsilon$. The mean hitting time is measured from
a minimum to a target containing radius-$\varepsilon$ balls around the other minima of no
greater energy.
Theorem 6.2 treats a union of minimum balls of radius at least $\varepsilon$, each containing
no other minimum or saddle, under additional conditions on the non-target minima. Its
relative error also includes an $O(\varepsilon^{\alpha/2})$ term. Equation (2.27), with the
Gibbs-weighted equilibrium measure normalized by capacity as in Eq. (2.13), expresses the
averaged mean time as a committor-weighted Gibbs mass divided by capacity.

The Lean entry independently recovers the leading laws on the common two-well hypotheses
using direct capacity and Poisson estimates. It treats exactly two minima, one
nondegenerate index-one saddle above both, and fixed smooth terminals. It gives an
exponentially accurate pointwise mass-to-capacity formula on compact subsets of the starting
well and normalized expansions through order $N$ with $O(\varepsilon^{N+1})$ remainders for both
capacity and mean time, for either ordering of the well energies and for equal energies.
[Bovier–Eckhoff–Gayrard–Klein (2004)](https://doi.org/10.4171/jems/14)

Helffer, Klein and Nier give full expansions for the small Witten eigenvalues under their
confinement and generic labelling assumptions, with a unique depth minimizer and a unique
strict saddle at each relevant step (Theorem 5.1).
For their common whole-space setting with Bovier, Gayrard and Klein,
take the Witten potential $f=U/2$ and $h=\varepsilon$ and divide the Witten eigenvalues by $h$
to obtain the eigenvalues of the nonnegative diffusion operator. Bovier, Gayrard and Klein's
exponentially accurate reciprocal comparison (Theorem 1.2, Eq. (1.9)) then transfers the
expansions to the mean times from the specified minima to the union of radius-$\varepsilon$
balls at earlier minima in the strictly separated hierarchy. This spectral route gives all
orders without explicit higher mean-time coefficients. With equal well energies the unpinned
gap has contributions from both directions (Le Peutrec and Michel, Remark 1.10).
The direct capacity and Poisson argument gives a pointwise expansion on compacts also at
equal well energies, with the next coefficient explicit.
[Helffer–Klein–Nier (2004)](https://doi.org/10.21711/231766362004/rmc265) ·
[Bovier–Gayrard–Klein (2005)](https://doi.org/10.4171/jems/22) ·
[Le Peutrec–Michel (2020)](https://doi.org/10.2140/pmp.2020.1.3)

Avelin, Julin and Viitasaari prove a leading geometric capacity estimate for radius-$\varepsilon$
balls about the minima (Theorem 1). Under their structural assumptions, the estimate combines
local comparisons in series or parallel with relative $o(1)$ error and allows degenerate local
models. Their separating hypersurfaces may have boundary. The library gives relative
$O(\varepsilon)$ for the weighted distance and separating area formula with fixed smooth
terminals and closed embedded separating hypersurfaces in its single-saddle Morse setting.
Earlier finite-barrier calculations include the first correction for a
Rayleigh-quotient approximation in a symmetric two-dimensional model (Drozdov and Talkner,
Section II.B).
[Avelin–Julin–Viitasaari (2023)](https://arxiv.org/abs/2206.13206) ·
[Drozdov–Talkner (1996)](https://doi.org/10.1103/PhysRevE.54.6160)

### Literature: Tied-saddle network

Avelin and Julin identify the leading capacity between radius-$\varepsilon$ balls about two
minima with the effective conductance of their saddle network up to relative $o(1)$ for
admissible potentials (Definition 1.1 and Theorem 1). Rezakhanlou and Seo obtain a limiting
chain on the deepest valleys at a common saddle height (Theorem 2.4), with conductances traced
through the other components. Lee and Seo give the mean time from a specified minimum to the
union of radius-$\varepsilon$ balls around minima in the other sublevel components. Their
result allows ties among the lowest minima and gate saddles, with relative error
$O(\sqrt{\varepsilon}\log(1/\varepsilon))$ (Part I, Theorem 3.5 and Remark 3.6(2)).
Their Part II gives convergence of the rescaled trace projected onto the deepest-valley
indices for overdamped elliptic diffusions with a Gibbs invariant measure and a drift perturbation
that is orthogonal to the potential gradient and divergence-free (Theorem 3.5). The proof uses
the resolvent approach of Landim, Marcondes and Seo. The chain limits describe rescaled
dynamics. Estimates for pointwise mean hitting times require control of the killed problem.
[Avelin–Julin (2024)](https://arxiv.org/abs/2210.08787) ·
[Rezakhanlou–Seo (2023)](https://doi.org/10.1214/22-aihp1275) ·
[Lee–Seo I (2022)](https://doi.org/10.1007/s00440-021-01102-z) ·
[Lee–Seo II (2022)](https://doi.org/10.1007/s10955-022-02986-4) ·
[Landim–Marcondes–Seo (2025)](https://doi.org/10.4171/JEMS/1398)

The Lean entry has a common index-one saddle height $H$, a starting cluster with bottom $h$,
and a finite graph including the incident saddles between distinct clusters. It requires the
free minima to have energy at least $h$ and the free minima at energy $h$ to be represented in
the graph. For a target consisting of minimum balls it gives an exponentially accurate
compact-uniform comparison to the grounded Green formula using physical saddle-box
conductances and cluster masses. Expanding those inputs yields the full scaled time series,
with an $O(\varepsilon^{N+1})$ truncation error and an explicit first correction in terms of
the mass and edge coefficients. The exponential error in the diffusion comparison is what
allows the network's first thermal coefficient to carry over to the pointwise mean time.

### Literature: Slow spectrum

Bovier, Gayrard and Klein compare the unpinned small eigenvalues with capacity divided by
the squared Gibbs $L^2$ norm of the committor under strict depth separation and unique
nondegenerate gates (Theorem 1.2). Michel treats ties for the unpinned Witten Laplacian with
exponentially accurate matrix comparisons and full expansions (Theorems 2.8 and 5.8).
Le Peutrec and Michel give leading laws for non-reversible Gibbs diffusions under generic
labelling. Bony, Le Peutrec and Michel treat Fokker–Planck operators satisfying their Gibbs,
Morse, confinement and resolvent hypotheses (the latter from Harmo and Hypo).
Theorem 2 gives full expansions with generic labelling. Theorem 3 states the graded
comparison under weaker labelling hypotheses, with
the detailed proof and explicit Theorem 6 treating type I minima and Remark 6.10 describing
the adaptation for type II. For killed operators, Helffer and Nier give full Dirichlet
expansions under generic hypotheses on a compact manifold with boundary (Theorem 7.1).
Le Peutrec, Michel and Nectoux give an exponentially accurate comparison of the principal
killed eigenvalue with the reciprocal mean exit time on compact subsets of the deterministic
attraction basin in a bounded domain, under their orthogonal-drift and one-well assumptions
(Theorem 1(b)).
[Bovier–Gayrard–Klein (2005)](https://doi.org/10.4171/jems/22) ·
[Michel (2019)](https://arxiv.org/abs/1702.01837) ·
[Le Peutrec–Michel (2020)](https://doi.org/10.2140/pmp.2020.1.3) ·
[Bony–Le Peutrec–Michel (2025)](https://doi.org/10.4171/JEMS/1461) ·
[Helffer–Nier (2006)](https://doi.org/10.24033/msmf.417) ·
[Le Peutrec–Michel–Nectoux (2024)](https://doi.org/10.1007/s00220-024-05032-4)

At a common saddle height $H$, the Lean entry has a nonempty target and requires every free
minimum to lie at height $h$ or higher, with the minima at $h$ represented in the graph and the
fast minima able to reach the target over barriers strictly below $H-h$ measured from their
own energies. It counts the $n_h$ slow values, identifies the logarithmic scale of the next
one, and compares the first $n_h$ Dirichlet min–max values with the lowest $n_h$ grounded
conductance–mass pencil roots to exponential relative accuracy. After scaling, each such
continuum min–max value differs from its fixed leading reduced-pencil root by
$O(\varepsilon)$. When that root is simple, the scaled min–max value has a full expansion
with an explicit first correction. These estimates give Dirichlet analogues of the leading
small-spectrum laws and Michel's full expansions. Under the starting-cluster and path
conditions, when the starting cluster is the unique slow vertex, the first Dirichlet value
agrees with the reciprocal Poisson mean time to exponential relative accuracy, uniformly
on compact subsets of that cluster.

### Literature: Global comparison

Michel's labelling by separating heights and depths gives graded spectral matrices for the
unpinned Witten Laplacian, including coincident depths and multiple saddles. Bony, Le Peutrec
and Michel give a related graded reduction under the Fokker–Planck hypotheses above. With
the empty pin set, the Lean min–max values are those of the whole-space Gibbs-weighted
form. On common Euclidean hypotheses the global comparison recovers the leading law of
Bovier, Gayrard and Klein for separated depths and unique gates, the all-orders law of Helffer,
Klein and Nier under their generic hypotheses, and Michel's all-orders small-eigenvalue
asymptotics including ties, with the Witten normalization above.

The Lean result also allows Dirichlet conditions on chosen minimum balls. The proof uses
merger pencils built from actual saddle-box conductances and minimum-ball masses, at
possibly different saddle heights. It proves an exponentially accurate relative comparison,
a count below a fixed threshold and all-orders expansions of the scaled positive values
indexed by the pool below that threshold, uniformly over pin sets. The first splitting of a
repeated leading root is given by the spectrum of an explicit matrix on its leading
eigenspace.
[Michel (2019)](https://arxiv.org/abs/1702.01837) ·
[Bony–Le Peutrec–Michel (2025)](https://doi.org/10.4171/JEMS/1461) ·
[Bovier–Gayrard–Klein (2005)](https://doi.org/10.4171/jems/22) ·
[Helffer–Klein–Nier (2004)](https://doi.org/10.21711/231766362004/rmc265)

### Literature: Absorption and ties

The reciprocal comparison of Bovier, Gayrard and Klein (Theorem 1.2) relates unpinned
eigenvalues to mean times to radius-$\varepsilon$ balls around earlier minima in a strictly
separated hierarchy. Michel's depth blocks describe the unpinned
case with ties. The Lean entry compares min–max values before and after imposing Dirichlet
conditions on minimum balls. At a given depth it characterizes when pinning all deeper minima
preserves the unpinned block to exponential relative accuracy. It also gives the corrected
pin set and index shift in the presence of merger ties, and identifies the roots preserved by
pinning below a fixed merger bottom.
[Bovier–Gayrard–Klein (2005)](https://doi.org/10.4171/jems/22) ·
[Michel (2019)](https://arxiv.org/abs/1702.01837)

## Verification

### What is checked

- **Statements.** Each frozen definition and theorem has its own file under
  [`EyringKramer/Frozen/`](EyringKramer/Frozen), with 123 definitions in `Defs/` and 45 theorems
  in `Thm/`. The directories contain 41 definitions and 23 theorems at the top level, 32
  definitions and 10 theorems directly in `Multiwell/`, 16 definitions and 4 theorems in
  `Multiwell/Spectral/`, and 34 definitions and 8 theorems in `Multiwell/Hierarchy/`.
  Each file has exactly one declaration. The [manifest](formalization/manifest.json)
  records SHA-256 hashes of each definition file and, for each theorem file, of all bytes before
  and after the proof body, together with the files of the definitions it uses. Each proof body
  delegates with `by exact` to a theorem in `EyringKramer.Provider`,
  `EyringKramer.Provider.Multiwell`, or its `HeightSaddle`, `Spectral` and `Hierarchy`
  subnamespaces. The frozen statements and their definitions specify the results proved
  by the library.
- **Proofs.** All 45 theorems are proved without `sorry`, and each depends only on the axioms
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
  - Tau Ceti `main-2026-12-02` (`f84473ed07d942eadb7c03b49f24256837200ab6`)
    ([TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti)), which pins the same
    toolchain and Mathlib commit;
  - the transitive Mathlib dependencies (batteries, aesop, Qq, ProofWidgets, plausible,
    LeanSearchClient, import-graph, Cli) at the commits listed in the manifest.
- Python 3.10 or newer for the checking scripts.
- A machine with several cores and about 5 GB of free memory (peak usage). On a 24-core
  machine, `lake exe cache get` followed by `lake build` in a fresh clone (downloading the
  Mathlib cache and compiling the needed Tau Ceti modules and the whole library) took about
  16–17 minutes, and the full guard suite about an hour.

### Build

```sh
git clone https://github.com/BennyAvelin/EyringKramersFormal.git
cd EyringKramersFormal
lake exe cache get   # download prebuilt Mathlib artifacts
lake build           # builds the needed Tau Ceti modules from source, then the library
```

Tau Ceti has no artifact cache; the first `lake build` compiles the Tau Ceti modules the library
imports (several hundred files) before the project itself.

The build prints style-linter warnings (`linter.style.openClassical`) for some files in
`EyringKramer/Frozen/`. They concern coding style only and do not affect the statements or
proofs.

### Axioms

For each theorem in the manifest, a file such as

```lean
import EyringKramer.Frozen.Thm.CapacityExpansion

#print axioms EyringKramer.capacity_expansion
```

run with `lake env lean Axioms.lean` prints

```text
'EyringKramer.capacity_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check all 45 theorems, one Lean process per theorem (this is what CI runs):

```sh
bash scripts/check_axioms.sh
```

The Python 3 checker shares manifest validation with the frozen-statement checker. It validates
every entry and requires the theorem entries to cover exactly the Lean files under
`EyringKramer/Frozen/Thm/` before starting any probes. It runs `lake env lean` with standard
input redirected to `/dev/null` and a 120-second timeout per probe. It checks the combined
standard output and standard error for valid UTF-8 and rejects control and nonprinting characters
other than newlines and tabs.
Each probe must exit successfully and produce exactly one Lean report for the exact theorem name.
The dependency list must be nonempty and contain distinct names from `propext`, `Classical.choice`
and `Quot.sound`. Strict subsets are allowed. A theorem with zero axioms must use Lean's
`does not depend on any axioms` form. The checker prints each validated axiom list and escapes
the output of failed probes in its diagnostics. It exits successfully and prints `AXIOMS OK`
as its final line only after every theorem passes.
Importing all 45 theorem modules into a single Lean process maps every `.olean` of the dependency
closure into memory and can exceed the default Linux limit `vm.max_map_count`. One process per
theorem avoids this.

### Frozen statements

```sh
python3 scripts/check_frozen_anchors.py --root . --manifest formalization/manifest.json
```

The checkers reject invalid UTF-8, duplicate JSON keys at any depth, non-JSON constants such as
`NaN` and `Infinity`, and manifests whose top-level value is anything other than an object.
The frozen-statement checker prints `FROZEN-ANCHOR GUARD OK` when the frozen statements match
their recorded hashes and each file contains exactly one declaration with the recorded name.
Each theorem body delegates to its recorded provider theorem.

### Guard suite and kernel replay

```sh
scripts/guards/run_all.sh --all
```

Run it after `lake build` (it reads the compiled dependencies but never builds them). It exits
with status zero and prints `GUARDS OK` only if all of the following pass
(details in [`scripts/guards/README.md`](scripts/guards/README.md)):

1. the frozen-statement check above;
2. module-header, visibility and line-length checks on every Lean file;
3. a source lint rejecting unlisted `sorry` holes, `admit`, `axiom`/`constant` declarations, `sorryAx`,
   `native_decide`, custom elaborators, macros and syntax extensions, `run_*` commands and
   `debug.*` options. It also checks for `unsafe` and `partial`, with a single
   exception for the standalone replay driver `scripts/guards/KernelReplay.lean`,
   which uses `unsafe` to release imported environment data after replay. Configured Challenges
   permit their listed theorem holes and the exact cache reset shown in the generated files;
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

These scripts check that an unmodified checkout builds and satisfies the properties listed above.
The checks rely on the manifest, frozen files, file layout, and scripts as shipped.
Examine the repository history and its commits to assess deliberate changes to any of them.

## Repository layout

- [`EyringKramer/Frozen/`][frozen] — 123 definitions and 45 theorem statements, one per file
- [`EyringKramer/Provider/`](EyringKramer/Provider) — One module per listed theorem, proving it
  from the rest of the library
- [`EyringKramer/Foundations/`](EyringKramer/Foundations) — Gibbs measure, generator, weak
  gradients, weighted Sobolev spaces, saddle coordinates
- [`EyringKramer/Setting/`](EyringKramer/Setting) — Consequences of the assumptions: saddle spectrum
  and Taylor expansions, smooth domains, boundary traces
- [`EyringKramer/Passage/`](EyringKramer/Passage) — Topology of the wells, descending flow, saddle
  passage, separating surfaces
- [`EyringKramer/GaussianIntegration/`](EyringKramer/GaussianIntegration) — Laplace-type Gaussian
  estimates with signed cubic remainders
- [`EyringKramer/Geometry/`](EyringKramer/Geometry) — Weighted distance and separating area
  estimates, geometric capacity formula
- [`EyringKramer/Poisson/`](EyringKramer/Poisson) — Weighted Dirichlet and Poisson problems,
  regularity, Gauss–Green formulas, mean hitting time
- [`EyringKramer/Capacity/`](EyringKramer/Capacity) — Trial functions, unit flows and Thomson's
  principle; the relative $O(\varepsilon)$ capacity estimate
- [`EyringKramer/Correctors/`](EyringKramer/Correctors) — Polynomial corrector calculus (`Algebra/`)
  and the global corrector and capacity expansion (`Analysis/`)
- [`EyringKramer/Localization/`](EyringKramer/Localization) — Gibbs localization in the starting
  well, killed semigroup, Poincaré estimates, relative flatness
- [`EyringKramer/Time/`](EyringKramer/Time) — Mean hitting time: capacity quotient, Laplace
  expansion of the well mass, time coefficients
- [`EyringKramer/Coefficients/`](EyringKramer/Coefficients) — Explicit weight polynomials and first
  two coefficients, inverse formula, sign-change example
- [`EyringKramer/Examples/`](EyringKramer/Examples) — The sharpness example (`Sharpness/`) and the
  quartic double well (`Quartic/`)
- [`EyringKramer/Multiwell/`](EyringKramer/Multiwell) — Multiwell landscapes: saddle spectra and
  sublevel geometry (`Geometry/`), exterior Poisson problems and Gibbs coercivity (`Analytic/`),
  local saddle boxes and conductance expansions (`LocalSaddle/`), cluster mass expansions (`Mass/`),
  the grounded network and time coefficients (`Network/`), the comparison with the network formula
  (`Comparison/`), shared foundations (`Foundations/`)
- [`EyringKramer/Multiwell/Spectral/`][spectral-code] — Slow min–max and network pencil estimates
- [`EyringKramer/Multiwell/Hierarchy/`][hierarchy-code] — Merger trees, pencils and absorption
- [`EyringKramer/Lib/`](EyringKramer/Lib) — General-purpose lemmas (calculus, Gaussians, geometry,
  linear algebra, measure theory, ODE, Sobolev, topology)
- [`RegistryEntries/`](RegistryEntries) — Generated Challenge and Solution modules
- [`palomar/`](palomar) — Entry configs for Comparator
- [`formalization.yaml`](formalization.yaml) — Project metadata
- [`formalization/`](formalization) — `manifest.json` (statement hashes) and `environment.json`
  (pinned environment)
- [`scripts/`](scripts) — `check_frozen_anchors.py`, the axiom check `check_axioms.sh` and the guard
  suite `guards/`, and the [Palomar generator](scripts/palomar/generate.py)

[frozen]: EyringKramer/Frozen
[spectral-code]: EyringKramer/Multiwell/Spectral
[hierarchy-code]: EyringKramer/Multiwell/Hierarchy

## Dependencies and attribution

- [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0).
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache 2.0). The following files are
  copyright, wholly or in part, the Tau Ceti contributors, as stated in their headers:
  `EyringKramer/Lib/Sobolev/ChartChainRule.lean`, `EyringKramer/Lib/Sobolev/ChartJacobian.lean`,
  `EyringKramer/Lib/Sobolev/Pullback.lean`, `EyringKramer/Lib/ODE/SmoothFlow.lean`,
  `EyringKramer/Poisson/Sobolev.lean`, `EyringKramer/Localization/EulerApproximation.lean`,
  `EyringKramer/Localization/WeakEstimates.lean`, `EyringKramer/Setting/NormalSliceEmbedding.lean`,
  `EyringKramer/Multiwell/Analytic/DimensionOneLift.lean`,
  `EyringKramer/Multiwell/Analytic/RescaledEstimates.lean`,
  `EyringKramer/Multiwell/Analytic/WeightedDensity.lean`,
  `EyringKramer/Multiwell/Spectral/Analytic/AnnularTail.lean`,
  `EyringKramer/Multiwell/Spectral/Local/CubePoincareAnalytic.lean`,
  `EyringKramer/Multiwell/Spectral/Network/MatrixBoundsCompact.lean`.
- [`scripts/guards/KernelReplay.lean`](scripts/guards/KernelReplay.lean) adapts
  `LeanChecker.replayFromImports` from Lean 4 (Kim Morrison, Sebastian Ullrich; Apache 2.0); see
  [`scripts/guards/NOTICE`](scripts/guards/NOTICE) and
  [`scripts/guards/LICENSE`](scripts/guards/LICENSE).

## License

Apache 2.0; see [LICENSE](LICENSE).
