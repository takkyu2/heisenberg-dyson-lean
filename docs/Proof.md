# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module inventory](Modules.md) ·
[Verification](Verification.md)

This document summarizes the mathematical architecture of the formal proof of
the seven theorems in [`Solution.lean`](../Solution.lean). The development
splits cleanly into two layers: a self-contained 809-module fixed-temperature
core ([`Dyson/Core.lean`](../Dyson/Core.lean)) and a 482-module low-temperature
asymptotic layer covering the Bloch magnetization expansion, the two-tag
scattering constant and certificates of width $10^{-20}$, and the Dyson
spin-stiffness expansion.

## 1. Finite-volume representation and pressure (`exchange_clocks`, `spontaneous_order`)

On the periodic simple cubic torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$
($V = L^3$, $L \ge 3$), each undirected bond appears once in the positively
oriented edge set $E_L$ ($|E_L| = 3 L^3$). Expanding the matrix exponential in
$Z_z(\beta, t_{\mathrm{x}}; h, \theta) = e^{-s |E_L|} \mathrm{Tr}(e^{h M_z} e^{-\beta H_z(t_{\mathrm{x}}, \theta)})$
into chronological edge words $\omega = (e_1, \dots, e_n)$ and summing over
spin assignments constant on each permutation cycle $C$ yields the exact
generating series ([`Dyson/Core/Torus.lean`](../Dyson/Core/Torus.lean)):

$$
Z_z(\beta, t_{\mathrm{x}}; h, \theta)
  = \sum_{n \ge 0} e^{-s |E_L|} \frac{s^n}{n!}
    \sum_{\omega \in E_L^n} \prod_C
      \Bigl(e^{h |C|/2 + \mathrm{i}\theta W_C} + e^{-h |C|/2 - \mathrm{i}\theta W_C}\Bigr),
$$

where $W_C \in \mathbb{Z}$ is the first-coordinate lifted displacement summed
around cycle $C$ divided by $L$, satisfying $\sum_C W_C = 0$ for every word.
Differentiating twice at $\theta = 0$ (dominated by Poisson moments at fixed
volume) gives $R_z(0) = R_y(0) = A_L = (\beta L)^{-1} \mathbb{E}_0[\sum_C W_C^2]$
([`Dyson/Core/Response.lean`](../Dyson/Core/Response.lean)).

Tiling $\Lambda_{N L}$ by $N^3$ disjoint cubes of side $L$ changes
$\log \mathrm{Tr} \exp(s \sum_e P_e + h M_z)$ by at most $|s|$ per cut bond,
giving the explicit surface error
$|V^{-1} \log \mathrm{Tr}\exp(\cdots) - p(s, h)| \le 6 |s| / L$
([`Dyson/Core/Pressure.lean`](../Dyson/Core/Pressure.lean)). Thus the
thermodynamic pressure $p(s, h)$ exists along all even side lengths
$L = 2(n+2) \ge 4$ for every $s, h \in \mathbb{R}$; convexity and spin-flip
symmetry yield existence of the right derivative $m(s) = \partial_{h+} \phi_s(0) \in [0, 1/2]$
for all $s \ge 0$ ([`Dyson/Core/Magnetization.lean`](../Dyson/Core/Magnetization.lean)).

## 2. Rank-one determinants, sparse pins, and spontaneous order

Because $P_e - I$ has rank at most $1$ on single-label transport, every affine
matrix compression $X \mapsto \det(D + P X Q)$ averages identically over
independent Poisson exchange clocks
([`Dyson/Core/DetClock.lean`](../Dyson/Core/DetClock.lean)). Closing internal
wires via Schur complements detects absence of interior cycles together with
first-hit transitions ([`Dyson/Core/PairPins.lean`](../Dyson/Core/PairPins.lean)).

At field $h > 0$, write $z = e^{-h}$ and $q = 1 - z$. Placing independent
up-spin pins at the seam with probability $q$ fixes the color of every pinned
cycle while leaving unpinned cycles with weight $2$; integrating out the pins
recovers the cycle weights $1 + z^{|C|}$. Adaptively exposing the union $B$ of
cycles avoiding the pins leaves a conditional hole network governed by the
prior clock law conditioned on no interior cycles
([`Dyson/Core/Exposure/`](../Dyson/Core/Exposure/)). Its site density satisfies
$V^{-1} \mathbb{E}|B| = 1 - 2 m_L(s, h)$.

Multiaffine stability of wire polynomials implies conditional negative
dependence in the cycle-weighted cut ensemble
([`Dyson/Core/Stable/`](../Dyson/Core/Stable/)). Combined with discrete
Poincaré/Nash smoothing on dynamic hole environments
([`Dyson/Core/Geometry/`](../Dyson/Core/Geometry/),
[`Dyson/Core/Pass/`](../Dyson/Core/Pass/),
[`Dyson/Core/Sweeps/`](../Dyson/Core/Sweeps/)) and dyadic scale bracketing
$2^{80} u^8 \le s \le 2^{88} u^8$, letting $L \to \infty$ at fixed $h > 0$ and
then $h \downarrow 0$ gives
([`Dyson/Core/Dilute/Positive.lean`](../Dyson/Core/Dilute/Positive.lean)):

$$
m(s) \ge \frac{95}{192} > 0, \qquad
0 \le \frac{1}{2} - m(s) \le C_{\mathrm{mag}}\,s^{-3/2}
$$

for all sufficiently large $s$, without any prior ordering hypothesis.

## 3. Box concentration, total-spin radius, and long-cycle mass

1. **All-scale box concentration (`Concentration s`).**
   For a deterministic centered function $f$ ($|f_i| \le 1$, zero sum on every
   block $D \in U$ of volume $\ge R^3/8$ and lifted coordinatewise diameter
   $\le 4 R$), setting $q = (b/R)^2$ expresses the transverse two-point
   insertion through the discounted resolvent $v = q(1 - z U)^{-1} f_H$, giving
   $2 q \mathbb{E}[D_f^2] \le K_s b V$
   ([`Dyson/Core/Bridge/`](../Dyson/Core/Bridge/)). A complex-field zero-free
   strip $|\mathrm{Im}\,u| < 8$ controls the cumulant generating function of
   $q D_f / 64$ from the variance at $0$ out to real argument $\log(1/b)/8$
   (in contrast to the origin-centered disk used for the longitudinal replica
   comparison below)
   ([`Dyson/Core/Disk/`](../Dyson/Core/Disk/),
   [`Dyson/Core/Laplace/`](../Dyson/Core/Laplace/)). Rotating the spin axis by
   zero-field $SU(2)$ invariance yields the all-scale tail
   $\Pr_0(|D_f| > C_s V / \log(1/b)) \le 2 \exp(-b^2 V / R^2)$ for all
   $L \ge R \ge N$ and $0 < b < 1$ with $b^4 R \ge 1$, and substituting
   $b = R^{-\varepsilon/2}$ gives the fixed-exponent form for
   $0 < \varepsilon \le 1/2$
   ([`Dyson/Core/MeasureSpin/Concentration.lean`](../Dyson/Core/MeasureSpin/Concentration.lean)).
2. **Total-spin radius concentration.**
   The total-spin Casimir $S^2 = S^- S^+ + M_z^2 + M_z$ is Hermitian on every
   torus, with eigenvalues $J(J+1)$ and uniform magnetic-level weights
   $-J, \dots, J$ inside each zero-field multiplet
   ([`Dyson/Core/Casimir.lean`](../Dyson/Core/Casimir.lean),
   [`Dyson/Core/Multiplet.lean`](../Dyson/Core/Multiplet.lean)). The upper tail
   $J/V > m(s) + d$ follows directly from the pressure upper bound at highest
   weight. The lower tail $J/V < m(s) - d$ is ruled out at rate $C e^{-c L}$
   via a two-replica comparison and maximum-modulus contradiction against a
   supporting linear bound on the single-replica log-partition increment
   ([`Dyson/Core/Replicas/`](../Dyson/Core/Replicas/),
   [`Dyson/Core/Layers/Radius.lean`](../Dyson/Core/Layers/Radius.lean)).
3. **Long-cycle mass tails (`LongMass s`).**
   For $M(r) = V^{-1} \sum_{|C| \ge r} |C|$, the upper tail
   $\mu_0(M(r) > 2m(s) + \varepsilon) \le e^{-c' V}$ for all
   $r \ge r_0(s, \varepsilon)$ follows from the pointwise lower bound
   $\exp(h V M(r)/2 - V \log 2 / r) \le \prod_C \cosh(h |C| / 2) = w_h / w_0$
   on unnormalized cycle weights together with the thermodynamic pressure. For
   the lower tail $\mu_0(M(r) < 2m(s) - \varepsilon) \le C e^{-c \min(L, V/r)}$
   ($r \ge 1$), short-window local permutation insertions change $M(r)$ by at
   most $C_0 r / V$, and tilting by $\exp(-\lambda M(r))$ with
   $\lambda = \kappa \min(L, V/r)$ combines with the short-cycle variance bound
   $r V$, box concentration, and total-spin concentration
   ([`Dyson/Core/Mass/Tail.lean`](../Dyson/Core/Mass/Tail.lean)).

## 4. Stationary clock law and non-periodic density (`stationary_clocks`)

Two-cut stability and switch finite differences yield an $O_{s, h, F}(1/L)$
Cauchy bound for local cylinder expectations at fixed positive field $h > 0$,
without restricting one torus period to divide another
([`Dyson/Core/Switches/`](../Dyson/Core/Switches/)). Conditioning on the final
permutation transfers the local limit uniformly to $h = 0$ (and arbitrary
vanishing fields $h \downarrow 0$), producing a unique $\mathbb{Z}^3$-invariant
probability measure $\mu$ on $\Omega = (\mathrm{Bond} \times \mathrm{Bin}) \to \mathrm{Bool}$
(via weak compactness and cylinder uniqueness) realizing the $L = 2(n+2)$, $q = n!$ cylinder limits
([`Dyson/Core/FieldLaw/`](../Dyson/Core/FieldLaw/),
[`Dyson/Core/Process/`](../Dyson/Core/Process/)).

Box averages along $d \mathbb{Z}^3$ ($d \ge 1$) converge in $L^1$ by absorbing
sign choices into positive-field concentration, establishing $d\mathbb{Z}^3$
ergodicity ([`Dyson/Core/Ergodic/`](../Dyson/Core/Ergodic/)). Tracking a vertex
across $2^n$ dyadic bins fails only when two incident marks fall in the same
bin (probability $O(s^2 / 2^n)$, summable in $n$), so the lifted map stabilizes
almost surely to a bijection $p_\omega$ on $\mathbb{Z}^3$. Combining finite-step
tracking with `LongMass` identifies the non-periodic vertex density
$\mu(\{v \notin \mathrm{Per}(p_\omega)\}) = 2 m(s)$
([`Dyson/Core/OrbitLaw/Holes.lean`](../Dyson/Core/OrbitLaw/Holes.lean)).

## 5. Vanishing longitudinal response and stiffness limits (`winding_limit`)

Total-spin rotational invariance and multiplet selection rules yield two
relations at $\beta = 1, t_{\mathrm{x}} = s$: for each fixed total field
$c > 0$, $R_z(c) + 2 R_y(c) - 3 A_L \to 0$ as $L \to \infty$, and
$R_z(c) - B_L \to 0$ along large $c$ then large even $L$
([`Dyson/Core/Polar/`](../Dyson/Core/Polar/)). A revelation determinant
cancellation, real-tilt quadratic-form bounds, and shelter estimates force
$B_L \to 0$ and $R_y(c) - \tfrac{3}{2} A_L \to 0$ along the outward limit
($L \to \infty$ at fixed $c$, then $c \to \infty$)
([`Dyson/Core/Revelation/`](../Dyson/Core/Revelation/),
[`Dyson/Core/Shelter/`](../Dyson/Core/Shelter/),
[`Dyson/Core/Sizing/Limit.lean`](../Dyson/Core/Sizing/Limit.lean)).

Refreshing hole-to-hole clocks while keeping exposed bonds fixed represents
$R_y(h V)$ at finite mesh by the quadratic variational functional
$T = \langle d^2 + 2 z d F_j \rangle = \langle (d + z F_j - F_i)^2 \rangle + (1 - z^2) \langle F_i^2 \rangle$
where $F = b + z U F$ solves the discounted corrector equation
([`Dyson/Core/Refresh/`](../Dyson/Core/Refresh/),
[`Dyson/Core/Pointed/`](../Dyson/Core/Pointed/)). At fixed $h \in (0, 1]$,
geometric decay $z^{k+1}$ gives the thermodynamic limit
$\mathrm{transverse}(\beta, t_{\mathrm{x}}, h)$. To equate the outward limit
($c = h V$ fixed, then $c \to \infty$) with the inward limit ($h$ fixed, then
$h \downarrow 0$), a joint filter tracks both routes simultaneously
($h \to 0, h V \to \infty$): hole-to-all extension bounds ($`O_s(\eta^{1/4})`$),
ergodic sublinear growth of extended increments, and local connectivity via
discounted return traces prove uniqueness of the corrector gradient $G = F_j - F_i$
against all bounded local one-step observables
([`Dyson/Core/Extension/`](../Dyson/Core/Extension/),
[`Dyson/Core/Escape/Identification.lean`](../Dyson/Core/Escape/Identification.lean)).
Consequently $T$ has a single cluster point $K_\infty(\beta, t_{\mathrm{x}})$.
An independent height-shift argument along $(1, 1, 1)$ gives
$1 \le C_{s, \eta} \sqrt{2 T} + \eta + C_s \eta^{1/4}$, proving
$K_\infty(\beta, t_{\mathrm{x}}) > 0$ purely inside `Dyson.Core`
([`Dyson/Core/Conduct/Positive.lean`](../Dyson/Core/Conduct/Positive.lean)).

## 6. Bloch magnetization expansion (`bloch_law`)

For the continuous-time simple cubic heat kernel $p_t(a)$ ($t \ge 1$), changing
variables via $y = 2 \sin(k/2)$ without dividing by $\cos(k/2)$ and controlling
residuals by fourth Gaussian moments yields
([`Dyson/Thermal/Series.lean`](../Dyson/Thermal/Series.lean)):

$$
\left| n(s) - Z_{3/2}\,s^{-3/2} - \frac{3}{16}\,Z_{5/2}\,s^{-5/2} \right|
  \le 121\,\zeta(3)\,s^{-3}, \qquad
\left| \mathcal{B}(s) - \frac{1}{4}\,Z_{5/2}\,s^{-5/2} \right|
  \le 81\,\zeta(3)\,s^{-3}.
$$

Writing $d(s) = \tfrac{1}{2} - m(s)$, the lower bound
$n(s) - d(s) \le C_- s^{-3}$ is proved by applying the tangent minorant
$e^{-j x} \ge e^{-j y}[1 + j(y - x)]$ ($j = 1, \dots, N$) to plane-wave spin
raising operators $B = \sum_i f(i) S_i^+$ and reducing to double commutators
([`Dyson/Bloch/Tangent.lean`](../Dyson/Bloch/Tangent.lean)). The upper bound
$d(s) - n(s) \le C_+ s^{-43/16}$ refines the pinned return estimate using
low-frequency hole extension, Cauchy–Schwarz reflection onto static slices, and
two-sided $r$-period smoothing with $r = u^{20}$ and smoothing radius
$k = u^{14}$ ([`Dyson/Bloch/Magnet.lean`](../Dyson/Bloch/Magnet.lean)). Combining
both sides with the heat-kernel expansion proves `D1_strong` (exponent $43/16$),
`D1`, and `D2` (exponent $66/25 < 43/16$).

## 7. Two-tag scattering and certificates of width $10^{-20}$ (`two_tag_scattering`)

Two distinct labels $a \ne b$ evolving under the common rate-1-per-bond
interchange clocks share their separating bond when adjacent; uniformizing at
total rate $12$ gives a relative-coordinate Markov kernel $P$ on
$\mathbb{Z}^3 \setminus \{0\}$ that moves to $p + v$ with weight $2/12$ when
$p + v \ne 0$, and splits into swap ($-p$, weight $1/12$) and holding ($p$,
weight $1/12$) when $p + v = 0$. Defining
$M(p) = \langle D(k)^{-1} \prod_j \cos(p_j k_j) \rangle$ and
$A(p) = \tfrac{1}{2}[M(p + e_1) + M(p - e_1)]$, the explicit punctured-lattice
potential $F(p) = [A(p) - x M(p)] / [2(1 - x)]$ satisfies
$12(I - P) F = \mathbf{1}_{\{\pm e_1\}}$ on $\mathbb{Z}^3 \setminus \{0\}$ and
vanishes at infinity. By the maximum principle, the continuous-time axial
occupation integral equals $G = 2 F(e_1) = I/3 + 2 x / [3(1 - x)]$, hence
$1 + 2 G = Q$ ([`Dyson/Scattering/TwoTag.lean`](../Dyson/Scattering/TwoTag.lean)).

For numerical certification, integration by parts establishes the exact
three-term recurrence for $u_n = \langle (S/3)^{2n} \rangle$ ($S = \sum_j \cos k_j$):

$$
36(n+1)^3 u_{n+1} = 2(2n+1)(10n^2 + 10n + 3) u_n - n(4n^2 - 1) u_{n-1},
\qquad u_0 = 1, \quad u_1 = \frac{1}{6}.
$$

Summation by parts with $w(r) = (r+1)^{-2}$ proves $\sum_{n \ge 1} u_n \le 6$,
justifying integrability of $1/D$ and the series
$I = \sum_{n \ge 1} u_n$, $x = \tfrac{1}{2}(1 - 3 \sum_{n \ge 1} u_n / (2n - 1))$.
A 256-row kernel-checked integer witness ([`Dyson/Scattering/Rows.lean`](../Dyson/Scattering/Rows.lean))
evaluates the finite sums ($n = 1, \dots, 256$), while two adjoint rational
certificates (numerator degrees $16$ and $15$ over a degree $18$ denominator;
[`CertU`](../Dyson/Scattering/CertU.lean), [`CertV`](../Dyson/Scattering/CertV.lean))
bound each infinite tail ($n \ge 257$) to within $18 \times 10^{-23}$. Together
with an integer-square witness for the first 35 terms of $\zeta(5/2)$
([`Dyson/Thermal/ZetaInterval.lean`](../Dyson/Thermal/ZetaInterval.lean)) and
Euler–Maclaurin polynomial tail bounds ($E_- \le 0 \le E_+$) on $[36, \infty)$
([`Dyson/Thermal/ZetaTail.lean`](../Dyson/Thermal/ZetaTail.lean)), this yields
the closed intervals of width $10^{-20}$ for $Q$ and $C_{\mathrm{spin}}$
([`Dyson/Scattering/Interval.lean`](../Dyson/Scattering/Interval.lean),
[`Dyson/Thermal/Coefficients.lean`](../Dyson/Thermal/Coefficients.lean)).

## 8. Dyson spin-stiffness expansion (`dyson_stiffness`)

On a single-bond discrete mesh with step $\Delta$ ($2 n \Delta = s$, $n$ even),
the refreshed transverse response decomposes identically as
([`Dyson/Stiff/Balance.lean`](../Dyson/Stiff/Balance.lean)):

$$
\mathcal{T} = 2 s (1 - \nu) + D_{\mathrm{full}} - 2 z \langle b^{\mathrm{r}}, v \rangle,
$$

where $\nu$ is the exposed-site fraction, $D_{\mathrm{full}}$ is the excess
one-period squared displacement of holes beyond $2 s$ per hole, and
$v = (1 - z U)^{-1} b$ is the discounted corrector paired against the
time-reversed one-period drift $b^{\mathrm{r}}$.

1. **Exposed density:** positive-field Bloch comparison gives
   $|\nu - 2 n_s(z)| \le C s^{-66/25}$.
2. **Half-period cofactor and two-tag collision covariance:** fixing one tag's
   half-period record and expanding cofactors reduces $D_{\mathrm{full}}$
   (up to $2 s^{-33/20} + 2 s^{-161/100}$, including the mid-period crossing
   term [`Crossing.M5`](../Dyson/Crossing/Outlet.lean)) to $4 P_{J_s}$
   ($J_s = \lceil s^4 \rceil$), a prior expectation pairing one tag's return
   kernel with the centered squared displacement of all other tags
   ([`Dyson/Stride/`](../Dyson/Stride/), [`Dyson/Energy/`](../Dyson/Energy/)).
   Evaluating the shared-bond difference between coupled and independent
   generators yields
   $|P_J + s Q \sum_{r=1}^J z^r B(r s)| \le C s^{-13/8} + J\,\mathrm{bill}(L, s, \Delta)$
   ([`Dyson/Collision/`](../Dyson/Collision/),
   [`Dyson/Gas/Weighted.lean`](../Dyson/Gas/Weighted.lean)).
3. **All-lag corrector pairing:** dyadic multiscale box-average telescoping of
   the spatial currents gives the dual-norm estimate
   $|\langle f, U b \rangle| \le 2 s^{-19/20} \sqrt{\langle f, (1 - z U) f \rangle}$
   (and symmetrically for $U^\top b^{\mathrm{r}}$) uniformly in $h \in (0, 1/2]$,
   yielding $|\langle b^{\mathrm{r}}, v \rangle| \le s^{-161/100} + s^{-33/20}$
   ([`Dyson/Scales/Result.lean`](../Dyson/Scales/Result.lean),
   [`Dyson/Lag/End.lean`](../Dyson/Lag/End.lean)).

Assembling all error sources in [`Dyson/Stiff/Budget.lean`](../Dyson/Stiff/Budget.lean)
and taking limits in the strict order $\Delta \downarrow 0$, $L \to \infty$
(even), $h \downarrow 0$ ([`Dyson/Stiff/Ordered.lean`](../Dyson/Stiff/Ordered.lean))
yields a total normalized remainder of exponent $-261/100 < -13/5$, which is
absorbed into the explicit error bound $\le s^{-13/5}$ uniformly over all
positive factorizations $\beta t_{\mathrm{x}} = s$
([`Dyson/Stiff/Physical.lean`](../Dyson/Stiff/Physical.lean)).
