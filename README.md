# The Simple-Cubic Spin-1/2 Heisenberg Ferromagnet: From Bloch's Law to Dyson's Two-Magnon Scattering Factor in the Static Spin Stiffness

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module inventory](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves seven
theorems in the `Heisenberg` namespace for the nearest-neighbor
spin-1/2 Heisenberg ferromagnet on three-dimensional simple cubic tori
$\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$ across all even side lengths
$L = 2(n + 2) \ge 4$. Starting directly from finite-dimensional matrix
exponentials and traces with no external statistical-mechanics axioms or
ordering hypotheses, the proof establishes spontaneous ferromagnetic order
$m(s) > 0$, exponential concentration of total spin and box observables, a
unique $d\mathbb{Z}^3$-ergodic stationary infinite-volume interchange clock law
with non-periodic vertex density $2m(s)$, vanishing highest-weight longitudinal
twist response $B_L \to 0$, existence, positivity, and two-order agreement of
the thermodynamic spin winding stiffness $K_\infty(\beta, t_{\mathrm{x}}) > 0$,
Bloch's low-temperature magnetization expansion through order $s^{-5/2}$, and
Dyson's low-temperature expansion of the spin stiffness isolating the exact
two-magnon scattering constant $Q$:

$$
2 - \frac{K_\infty(\beta, t_{\mathrm{x}})}{t_{\mathrm{x}}} - 4\left(\frac{1}{2} - m(s)\right)
  = \frac{Q\,\zeta(5/2)}{(4\pi)^{3/2}}\,s^{-5/2} + O(s^{-13/5}),
$$

together with kernel-verified closed intervals of width $10^{-20}$ for both $Q$
and the full $s^{-5/2}$ spin-stiffness coefficient $C_{\mathrm{spin}}$.

All seven theorems depend solely on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), contain zero `sorry` or `native_decide`, and
are independently accepted by both Lean 4.36.0's default kernel and
`con-ron --jobs=2 --verified` (`91,223` exported declarations accepted; see
[docs/Verification.md](docs/Verification.md)).

## Model, conventions, and order of limits

Let $L \ge 3$ (and for thermodynamic limits, all even $L = 2(n + 2) \ge 4$),
$V = L^3$, and $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$. Let $E_L$ be the set
of $3 L^3$ positively oriented nearest-neighbor bonds (counting each undirected
bond once for $L \ge 3$), and let $P_e$ be the spin-exchange operator swapping
the two endpoints of bond $e$. Each site carries spin $\sigma_i \in \{\pm 1\}$
(encoded as `Bool` with `true` mapped to $+1$ and `false` mapped to $-1$). The
microscopic Hamiltonian, total $z$-magnetization, and dimensionless exchange
time are

$$
H_L = -t_{\mathrm{x}} \sum_{e \in E_L} P_e, \qquad
M_z = \frac{1}{2} \sum_{i \in \Lambda_L} \sigma_i^z, \qquad
\beta, t_{\mathrm{x}} > 0, \qquad
s = \beta t_{\mathrm{x}}.
$$

In spin-1/2 operator notation $`\mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i`$,
$`P_{ij} = 2\mathbf{S}_i \cdot \mathbf{S}_j + \tfrac{1}{2}`$, so
$`H_L = -2 t_{\mathrm{x}} \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j - \tfrac{1}{2} t_{\mathrm{x}} |E_L|`$.
The Peierls-twisted Hamiltonians $`H_z(t_{\mathrm{x}}, \theta)`$ and
$`H_y(t_{\mathrm{x}}, \theta)`$ apply a twist angle $\theta / L$ per step along
coordinate axis $0$ using Pauli matrices $\sigma^z$ and $\sigma^y$ (charges
$\pm 1$, twice the spin-1/2 generator $S^a = \sigma^a/2$). A dimensionless
longitudinal field $h$ is inserted once at the seam via
$`Z_a(\beta, t_{\mathrm{x}}; h, \theta) = e^{-s |E_L|} \mathrm{Tr}\bigl(e^{h M_z} e^{-\beta H_a(t_{\mathrm{x}}, \theta)}\bigr)`$,
and the second-derivative twist curvature is

$$
R_a(c) = -\frac{1}{\beta L}\,\mathrm{Re}\!\left.\frac{\partial_\theta^2 Z_a(\beta, t_{\mathrm{x}}; c/V, \theta)}{Z_a(\beta, t_{\mathrm{x}}; c/V, 0)}\right|_{\theta = 0},
\qquad a \in \{y, z\}.
$$

In the continuous-time random-interchange representation, each chronological
edge word $\omega = (e_1, \dots, e_n)$ receives independent rate-1 Poisson
weight $p_s(\omega) = e^{-s|E_L|} s^n / n!$, cycle-weighted zero-field mass
$p_s(\omega)\, 2^{\#C(\omega)}$, and normalized law
$\mu_{L, s}(\omega) = p_s(\omega)\, 2^{\#C(\omega)} / Z_{L, s}$. Writing
$W_C \in \mathbb{Z}$ for the lifted first-coordinate displacement summed around
cycle $C$ divided by $L$, set

$$
A_L(\beta, t_{\mathrm{x}}) = \frac{1}{\beta L}\,\mathbb{E}_{\mu_{L, s}}\!\left[\sum_C W_C^2\right].
$$

The order of limits is strictly enforced throughout:

1. **Thermodynamic pressure and spontaneous magnetization:** Fix $s, h \in \mathbb{R}$
   and send $L = 2(n+2) \to \infty$ to obtain
   $p(s, h) = \lim_L V^{-1} \log \mathrm{Tr} \exp(s \sum_e P_e + h M_z)$.
   Set $\phi_s(h) = p(s, h) - p(s, 0)$ and define the spontaneous magnetization
   as the right derivative $m(s) = \partial_{h+} \phi_s(0)$ (for $s \ge 0$).
2. **Spin winding stiffness:** For each sufficiently large fixed $s = \beta t_{\mathrm{x}}$,
   both the zero-field rescaled winding variance and the ordered transverse
   seam-field limit exist, agree, and are strictly positive:

   ```math
   K_\infty(\beta, t_{\mathrm{x}})
     = \lim_{\substack{L \to \infty \\ L\text{ even}}} \frac{3}{2}\,A_L(\beta, t_{\mathrm{x}})
     = \lim_{h \downarrow 0} \lim_{\substack{L \to \infty \\ L\text{ even}}} R_y(h V) > 0,
   ```

   where the inner volume limit exists for every fixed $h \in (0, 1]$. At finite
   volume $R_y(0) = R_z(0) = A_L$; both the order of limits ($L \to \infty$
   before $h \downarrow 0$) and the $SU(2)$ isotropy factor $3/2$ are essential.
3. **Low-temperature asymptotics:** Only after the thermodynamic and zero-field
   limits are taken is $s \to \infty$. The ratio $K_\infty(\beta, t_{\mathrm{x}})/(2 t_{\mathrm{x}})$
   depends only on $s$, and every low-temperature threshold in $s$ is uniform
   over all positive factorizations $\beta t_{\mathrm{x}} = s$.

## Verified theorems

[comparator.json](comparator.json) specifies all seven comparison targets in
the `Heisenberg` namespace. [Challenge.lean](Challenge.lean) (298 physical
lines, 16,390 bytes) imports only `Mathlib` and declares a single
`private axiom question` projected to the seven targets.
[Solution.lean](Solution.lean) proves all seven targets from [`Dyson/`](Dyson/)
without importing `Challenge.lean`.

| Theorem in `Challenge.lean` | Summary | Solution & Agreement |
| --- | --- | --- |
| [`exchange_clocks`](Challenge.lean#L290) | For every $L \ge 3$ and $\beta, t_{\mathrm{x}} > 0$: unbroken Hamiltonians at $\theta = 0$, exponent identity, `HasSum` normalization of `prior` and `law`, exact trace identity for `norm`, complex $(h, \theta)$ cycle generating series for $Z_z$, equality $R_z(0) = R_y(0) = A_L$, and `HasSum` representation of $A_L$. | [Solution](Solution.lean#L13) · [Exchange](Dyson/Agreement/Exchange.lean) |
| [`spontaneous_order`](Challenge.lean#L291) | Convergence to $p(s, h)$ for all $s, h \in \mathbb{R}$, right differentiability $\partial_{h+} \phi_s(0) = m(s)$ for all $s \ge 0$, Hermiticity of the Casimir operator $S^2$ for all $L \ge 1$, and for all sufficiently large $s$: $m(s) > 0$, all-scale and fixed-exponent box concentration `Concentration s` for all $L \ge R \ge N$, long-cycle mass tails `LongMass s` around $2 m(s)$, and total-spin radius concentration $\Pr(\lvert J/V - m(s) \rvert > d) \le C e^{-c L}$. | [Solution](Solution.lean#L15) · [Order](Dyson/Agreement/Order.lean) |
| [`stationary_clocks`](Challenge.lean#L292) | For all sufficiently large $s$: existence and uniqueness of the infinite-lattice clock probability measure $\mu$ realizing cylinder expectations along $L = 2(n+2)$ and $q = n!$ equal bins, $\mathbb{Z}^3$-translation invariance, $d\mathbb{Z}^3$-ergodicity for every $d \ge 1$, a measurable a.s. bijective one-period permutation $p$ obtained by dyadic refinement, and non-periodic vertex density $\mu(\{v \notin \mathrm{Per}(p)\}) = 2 m(s)$. | [Solution](Solution.lean#L17) · [Process](Dyson/Agreement/Process.lean) |
| [`winding_limit`](Challenge.lean#L293) | For all sufficiently large $s$: vanishing highest-weight longitudinal response $B_L \to 0$, and for every $\beta, t_{\mathrm{x}} > 0$ with $\beta t_{\mathrm{x}} = s$, strict positivity $K_\infty(\beta, t_{\mathrm{x}}) > 0$, convergence $(3/2) A_L \to K_\infty$, convergence $R_y(h V) \to \mathrm{transverse}(\beta, t_{\mathrm{x}}, h)$ for each $h \in (0, 1]$, and $\lim_{h \downarrow 0} \mathrm{transverse}(\beta, t_{\mathrm{x}}, h) = K_\infty$. | [Solution](Solution.lean#L19) · [Winding](Dyson/Agreement/Winding.lean) |
| [`bloch_law`](Challenge.lean#L294) | Existence of $C > 0$ such that for all sufficiently large $s$: summability of the simple cubic return and bond-difference sums $n(s)$ and $\mathcal{B}(s)$, $\lvert \tfrac{1}{2} - m(s) - n(s) \rvert \le C s^{-66/25}$ (sharpened internally to $s^{-43/16}$ in [`D1_strong`](Dyson/Bloch/Magnet.lean#L30)), and $\lvert \tfrac{1}{2} - m(s) - (Z_{3/2} s^{-3/2} + \tfrac{3}{16} Z_{5/2} s^{-5/2}) \rvert \le C s^{-66/25}$. | [Solution](Solution.lean#L21) · [Series](Dyson/Agreement/Series.lean) |
| [`two_tag_scattering`](Challenge.lean#L295) | Integrability of $1/D(k)$ on $(0, \pi]^3$, $0 < x < 1$, probability bounds $0 \le \mathrm{visit}(a, b, t) \le 1$ ($a \ne b, t \ge 0$), integrability of the axial contact probability on $(0, \infty)$, exact identity $1 + 2 G = Q$, strict negativity of the scattering term $-Q Z_{5/2}/2 < 0$, and certified closed intervals of width $10^{-20}$ for $Q$ and $C_{\mathrm{spin}}$. | [Solution](Solution.lean#L23) · [Series](Dyson/Agreement/Series.lean) |
| [`dyson_stiffness`](Challenge.lean#L296) | Uniformly over all $\beta, t_{\mathrm{x}} > 0$ with $\beta t_{\mathrm{x}} = s$ for all sufficiently large $s$: $K_\infty > 0$ and all four low-temperature identities below with explicit absolute remainder at most $s^{-13/5}$. | [Solution](Solution.lean#L25) · [Series](Dyson/Agreement/Series.lean) |

### Low-temperature expansions and certified constants

Let $D(k) = 3 - (\cos k_1 + \cos k_2 + \cos k_3)$, let
$\langle f \rangle = \pi^{-3} \int_{(0, \pi]^3} f(k)\,\mathrm{d}^3 k$, and let
$p_t(a) = \langle e^{-2 t D(k)} \prod_{j=1}^3 \cos(a_j k_j) \rangle$ be the
rate-1-per-direction simple cubic heat kernel. Define the lattice return sum
$n(s) = \sum_{j \ge 1} p_{j s}(0)$, the nearest-neighbor bond-difference sum
$\mathcal{B}(s) = \sum_{j \ge 1} [p_{j s}(0) - p_{j s}(e_1)]$, and
$Z_\alpha = \zeta(\alpha) / (4\pi)^{3/2}$. Then for all sufficiently large $s$
(uniformly over all positive factorizations $\beta t_{\mathrm{x}} = s$):

$$
\begin{aligned}
\frac{1}{2} - m(s)
  &= n(s) + O(s^{-66/25})
   = Z_{3/2}\,s^{-3/2} + \frac{3}{16}\,Z_{5/2}\,s^{-5/2} + O(s^{-66/25}), \\
\frac{K_\infty(\beta, t_{\mathrm{x}})}{2 t_{\mathrm{x}}}
  &= 1 - 2 n(s) - 2 Q \mathcal{B}(s) + E_1
   = 2 m(s) - 2 Q \mathcal{B}(s) + E_2, \\
2 - \frac{K_\infty(\beta, t_{\mathrm{x}})}{t_{\mathrm{x}}}
  &= 4\left(\frac{1}{2} - m(s)\right) + Q Z_{5/2}\,s^{-5/2} + E_3, \\
\frac{K_\infty(\beta, t_{\mathrm{x}})}{2 t_{\mathrm{x}}}
  &= 1 - 2 Z_{3/2}\,s^{-3/2} + C_{\mathrm{spin}}\,s^{-5/2} + E_4,
\end{aligned}
$$

with $\max_{1 \le j \le 4} |E_j| \le s^{-13/5}$ and
$C_{\mathrm{spin}} = -2\bigl(\tfrac{3}{16} + \tfrac{Q}{4}\bigr) Z_{5/2}$.
Here the two-magnon scattering constant $Q$ is defined from the punctured
simple cubic integrals

$$
I = 3\left\langle \frac{1}{D(k)} \right\rangle - 1, \qquad
x = \left\langle \frac{(\cos k_1 - \cos k_2)^2}{2 D(k)} \right\rangle, \qquad
Q = 1 + \frac{2}{3}\,I + \frac{4 x}{3(1 - x)} = 1 + 2 G,
$$

where $G$ is the continuous-time axial contact occupation integral for two
distinguishable labels evolving under the common interchange generator. All
endpoints in the following table are exact decimal rationals proved inside Lean
([`Dyson/Scattering/Interval.lean`](Dyson/Scattering/Interval.lean),
[`Dyson/Thermal/ZetaInterval.lean`](Dyson/Thermal/ZetaInterval.lean),
[`Dyson/Thermal/Coefficients.lean`](Dyson/Thermal/Coefficients.lean)):

| Quantity | Certified lower bound | Certified upper bound | Source |
| --- | ---: | ---: | --- |
| Watson constant $I$ | `0.51638605915197801815601` | `0.51638605915197801815620` | [`I_interval`](Dyson/Scattering/Interval.lean#L17) |
| Anisotropy integral $x$ | `0.18523745702555411605646` | `0.18523745702555411605675` | [`x_interval`](Dyson/Scattering/Interval.lean#L36) |
| $\zeta(5/2)$ | `1.34148725725091717975` | `1.34148725725091717976` | [`zeta_interval`](Dyson/Thermal/ZetaInterval.lean#L118) |
| Scattering constant $Q$ | `1.64739265821251824292` | `1.64739265821251824293` | [`Q_interval`](Dyson/Scattering/Interval.lean#L43) |
| Stiffness coefficient $C_{\mathrm{spin}}$ | `-0.03609781634012143635` | `-0.03609781634012143634` | [`spin_interval`](Dyson/Thermal/Coefficients.lean#L39) |

The rational certificate generator [`scripts/moments.py`](scripts/moments.py)
proposes the 256-row recurrence table and degree-18 adjoint rational weights;
Lean verifies every integer recurrence step and real-half-line polynomial
inequality internally without trusting any Python output.

## Reusable fixed-temperature core (`Dyson.Core`)

The 809-module fixed-temperature core [`Dyson/Core.lean`](Dyson/Core.lean) is
completely closed under imports (`Dyson.Core.*` and `Mathlib` only, enforced by
[`scripts/check.py`](scripts/check.py)) and does not depend on the heat-kernel
expansion, the two-tag scattering calculation, or any numerical certificate.
Importing `Dyson.Core` exposes [`Dyson.Core.bulk`](Dyson/Core.lean#L43), which
packages spontaneous order, pressure differentiability, all-scale box
concentration, total-spin radius concentration, long-cycle mass tails, the
unique stationary clock law, vanishing highest-weight longitudinal response,
and positivity/agreement of the two winding-stiffness limits at every
sufficiently large fixed $s$:

```lean
module
import Dyson.Core

open Filter Dyson.Core

example : ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, 0 < β → β * t = s →
    Limit.WindingLimit β t ∧ 0 < Limit.K β t := by
  filter_upwards [bulk] with s hs
  exact hs.winding
```

## Scope boundaries

To keep all formal claims exact, the following questions lie outside the scope
of this repository:

* **Individual cycle-length asymptotics and equal-length pairs:** we do not
  prove single-integer cycle-length distributions, equal-length pair
  asymptotics (Eq. (10)), contour phases, or conditional Gaussian winding
  distributions.
* **Uncolored interchange and critical thresholds:** we do not treat the
  unweighted ($M = 1$) random interchange process, determine the critical
  temperature $s_c$ or explicit lower bounds on the existential thresholds in
  $s$, classify all infinite-volume Gibbs states, or compute asymptotic orders
  beyond $s^{-5/2}$ (such as Dyson's $s^{-4}$ magnetization term).
* **Corrector uniqueness:** the harmonic-corrector uniqueness lemma in the
  proof of `winding_limit` uniquely identifies gradients tested against bounded
  local one-step observables, without fixing potential values up to additive
  constants.

## Verification and reproduction

Offline static checks (no Lean invocation required):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/check.py sources
PYTHONDONTWRITEBYTECODE=1 python3 scripts/moments.py --check
(cd docs/verification && sha256sum -c SHA256SUMS)
```

Full Linux x86-64 verification and dual-kernel Lake Comparator replay
(requiring Lean 4.36.0, pinned Mathlib `v4.36.0` cache, `bubblewrap`, and
Palomar's `con-ron` binary):

```bash
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0
export COMPARATOR_BWRAP=/opt/palomar/bin/bwrap
export CON_RON=/opt/palomar/bin/con-ron
lake exe cache get
VERIFY_JOBS=4 scripts/verify.sh
```

[`scripts/verify.sh`](scripts/verify.sh) runs the source contract check,
re-generates and compares the three rational certificate files (`CertU`,
`CertV`, `Rows`), builds all 1,292 buildable modules across 11 disjoint waves
(21 Lake jobs), audits all 38 declarations in [`Audit.lean`](Audit.lean), and
invokes [`scripts/compare.sh`](scripts/compare.sh) with a temporary Comparator
config enabling `con-ron --jobs=2 --verified` (keeping
[`comparator.json`](comparator.json) free of `external_kernels`). See
[docs/Verification.md](docs/Verification.md) for the complete Linux VM
verification logs, timings, memory footprint, and SHA-256
fingerprints.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, certificate generator, verification scripts, and
technical documentation. The verification recorded in
[docs/Verification.md](docs/Verification.md) is a local self-assessment rather
than independent third-party review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` for
mechanical preflight once the repository is public.
