# Module Inventory

[Overview](../README.md) · [Independent specification](../Challenge.lean) · 
[Proofs](../Solution.lean) · [Proof guide](Proof.md) · 
[Verification](Verification.md)

This repository contains **1,293 Lean 4 `module` files** (117,547 physical lines) 
organized into 123 logical groups: `Challenge.lean` (independent specification), 
`Audit.lean` (axiom check), and `1,291` solution modules (`Solution.lean` plus `1,290` modules under `Dyson/`, 
of which `809` modules form the self-contained fixed-temperature core `Dyson.Core`). 
Every directory and file link below matches the repository tree.

## 1. Entrypoints and interface bridges

*15 files, 1,120 lines.*

| Directory / group | Files | Lines | Role |
| --- | ---: | ---: | --- |
| [`Challenge.lean`](../Challenge.lean), [`Solution.lean`](../Solution.lean), [`Audit.lean`](../Audit.lean) | 3 | 367 | Independent Comparator specification (`Challenge.lean`), seven-theorem solution entry (`Solution.lean`), and 38-declaration axiom audit (`Audit.lean`). |
| [`Dyson/Statement.lean`](../Dyson/Statement.lean), [`Dyson/Core.lean`](../Dyson/Core.lean) | 2 | 335 | Mathlib-only shared statement copy (`Dyson/Statement.lean`) and fixed-temperature core umbrella (`Dyson/Core.lean`). |
| [`Dyson/Agreement/`](../Dyson/Agreement/) | 10 | 418 | Exact correspondence bridges between the internal `Dyson.Core`/`Dyson.*` definitions and the public `Heisenberg` specification in `Dyson.Statement`. |

## 2. Fixed-temperature core: finite volume, determinants, and spontaneous order (`Dyson/Core` A)

*173 files, 16,991 lines.*

| Directory / group | Files | Lines | Role |
| --- | ---: | ---: | --- |
| [`Dyson/Core/`](../Dyson/Core/) (top-level) | 54 | 5,680 | Microscopic spin operators, Gibbs trace expansion, Peierls twists, Casimir multiplets, pressure/magnetization, rank-one determinant averaging, first-return energy, and two-port resolvents. |
| [`Dyson/Core/Stable/`](../Dyson/Core/Stable/) | 25 | 2,479 | Multiaffine stability preservation under exchange clocks, Rayleigh determinant inequalities, and conditional negative dependence in cut ensembles. |
| [`Dyson/Core/Exposure/`](../Dyson/Core/Exposure/) | 20 | 1,912 | Adaptive exposure of pin-avoiding cycles, conditional hole networks, sparsity cutoffs, and blocked-site statistics. |
| [`Dyson/Core/Geometry/`](../Dyson/Core/Geometry/) | 29 | 2,568 | Lifted cubic boxes, discrete Poincaré inequalities, sparse binary-tree obstructions, long open paths, and torus energy estimates. |
| [`Dyson/Core/Pass/`](../Dyson/Core/Pass/) | 12 | 991 | Time-dependent discrete heat smoothing, Nash inequalities, absorption of local gradient costs, and finite-time return functionals. |
| [`Dyson/Core/Ports/`](../Dyson/Core/Ports/) | 6 | 595 | Cut relabeling and normalized two-color measures with arbitrary fixed pins. |
| [`Dyson/Core/Sweeps/`](../Dyson/Core/Sweeps/) | 15 | 1,550 | Sweep discretization, exponential spatial weights, and return estimates independent of test cardinality. |
| [`Dyson/Core/Dilute/`](../Dyson/Core/Dilute/) | 12 | 1,216 | Dyadic temperature bracketing, continuum clock limit, and proof of spontaneous magnetization $m(s) > 0$ with $1/2 - m(s) \le C_{\mathrm{mag}} s^{-3/2}$. |

## 3. Fixed-temperature core: box concentration, total-spin radius, and long-cycle mass (`Dyson/Core` B)

*190 files, 16,060 lines.*

| Directory / group | Files | Lines | Role |
| --- | ---: | ---: | --- |
| [`Dyson/Core/Pin/`](../Dyson/Core/Pin/) | 6 | 680 | Two-point seam insertions and pin-avoiding cycle reductions. |
| [`Dyson/Core/Bridge/`](../Dyson/Core/Bridge/) | 35 | 3,679 | Discounted resolvent estimates and extension from local comparisons to centered box partitions across all holes. |
| [`Dyson/Core/Disk/`](../Dyson/Core/Disk/) | 7 | 541 | Complex-field zero-free disk for partition functions. |
| [`Dyson/Core/Laplace/`](../Dyson/Core/Laplace/) | 6 | 540 | Cumulant generating function bounds from zero-field variance via zero-free disks. |
| [`Dyson/Core/MeasureSpin/`](../Dyson/Core/MeasureSpin/) | 10 | 890 | Deterministic all-scale and fixed-exponent box concentration tails (`F` and `FM_s`) and zero-field spin-axis rotation. |
| [`Dyson/Core/Boxes/`](../Dyson/Core/Boxes/) | 7 | 605 | Coarse-box translates and simultaneous coarse magnetization estimates. |
| [`Dyson/Core/FreeEnergy/`](../Dyson/Core/FreeEnergy/) | 11 | 945 | Finite-dimensional variational free-energy inequalities and diagonal/Kronecker trace utilities. |
| [`Dyson/Core/Packing/`](../Dyson/Core/Packing/) | 10 | 664 | Grid packings for variational test states. |
| [`Dyson/Core/Squares/`](../Dyson/Core/Squares/) | 8 | 522 | Finite-path squared-difference identities. |
| [`Dyson/Core/Cross/`](../Dyson/Core/Cross/) | 10 | 639 | Cross-term estimates between two replicas on cell partitions. |
| [`Dyson/Core/Windows/`](../Dyson/Core/Windows/) | 9 | 589 | Fixed-width local spin tests and axis projections. |
| [`Dyson/Core/Replicas/`](../Dyson/Core/Replicas/) | 7 | 582 | Two-replica pressure comparison and mirror trace inequalities. |
| [`Dyson/Core/Rigidity/`](../Dyson/Core/Rigidity/) | 5 | 356 | Complex logarithmic rigidity bounds for replica ratios. |
| [`Dyson/Core/Layers/`](../Dyson/Core/Layers/) | 15 | 1,086 | Exponential lower and upper tails for total-spin radius $\lvert J/V - m(s) \rvert$. |
| [`Dyson/Core/Symmetric/`](../Dyson/Core/Symmetric/) | 12 | 1,001 | Permutation-invariant block projections, attenuation, and Jensen bounds linking total-spin radius to short-window thinning. |
| [`Dyson/Core/Window/`](../Dyson/Core/Window/) | 10 | 817 | Short-window local exchange probability lower bounds. |
| [`Dyson/Core/Thinning/`](../Dyson/Core/Thinning/) | 12 | 1,072 | Inclusion-exclusion thinning for local box permutations preserving shared edges. |
| [`Dyson/Core/Mass/`](../Dyson/Core/Mass/) | 10 | 852 | Exponential lower and upper tails for long-cycle mass fractions (`Mass.H`). |

## 4. Fixed-temperature core: stationary clocks, longitudinal vanishing, and winding stiffness (`Dyson/Core` C)

*445 files, 37,495 lines.*

| Directory / group | Files | Lines | Role |
| --- | ---: | ---: | --- |
| [`Dyson/Core/Curvature/`](../Dyson/Core/Curvature/) | 13 | 1,001 | Spin-rotation algebra and second-derivative twist curvatures. |
| [`Dyson/Core/Polar/`](../Dyson/Core/Polar/) | 10 | 857 | Angular-momentum identities linking $R_z(c)$, $R_y(c)$, $A_L$, and highest-weight longitudinal response $B_L$. |
| [`Dyson/Core/Arc/`](../Dyson/Core/Arc/) | 17 | 1,240 | Seam-exiting displacements, affine determinant tests, and one-period update kernels. |
| [`Dyson/Core/Diamagnetic/`](../Dyson/Core/Diamagnetic/) | 6 | 435 | Diamagnetic torus bounds for tilted seam exchanges. |
| [`Dyson/Core/Revelation/`](../Dyson/Core/Revelation/) | 21 | 1,738 | Longitudinal revelation determinant cancellation and cutoff ratios. |
| [`Dyson/Core/Flight/`](../Dyson/Core/Flight/) | 12 | 878 | Stopped trajectories, second derivatives of ratios, and short-cycle decompositions. |
| [`Dyson/Core/Turns/`](../Dyson/Core/Turns/) | 14 | 1,064 | Path-turn operators and gate decompositions for stopped flights. |
| [`Dyson/Core/Relax/`](../Dyson/Core/Relax/) | 8 | 607 | Shifted quadratic-form relaxation estimates. |
| [`Dyson/Core/Offset/`](../Dyson/Core/Offset/) | 6 | 476 | Offset-exponential comparison bounds. |
| [`Dyson/Core/Arch/`](../Dyson/Core/Arch/) | 9 | 740 | Frozen-mesh discretization bounds for real tilts. |
| [`Dyson/Core/Shelter/`](../Dyson/Core/Shelter/) | 23 | 2,088 | Real-tilt quadratic forms and sheltered box-flux control. |
| [`Dyson/Core/BoxFlux/`](../Dyson/Core/BoxFlux/) | 7 | 611 | Failure accounting for box fluxes under real tilts. |
| [`Dyson/Core/Sizing/`](../Dyson/Core/Sizing/) | 7 | 578 | Vanishing of highest-weight longitudinal response $B_L \to 0$ and outward relation $R_y(c) - (3/2) A_L \to 0$. |
| [`Dyson/Core/Layer/`](../Dyson/Core/Layer/) | 13 | 1,120 | Finite-volume joint law of permutations and $q$-bin bond occupancy. |
| [`Dyson/Core/PortsMix/`](../Dyson/Core/PortsMix/) | 10 | 974 | Two-cut color polynomial disintegration and decoupling bounds. |
| [`Dyson/Core/Switches/`](../Dyson/Core/Switches/) | 13 | 1,348 | Switch finite-difference expansions, higher moments, and $O(1/L)$ local Cauchy bounds. |
| [`Dyson/Core/FieldLaw/`](../Dyson/Core/FieldLaw/) | 8 | 631 | Uniform transfer of local clock limits from small positive fields to zero field (`FieldLaw.Ordered`). |
| [`Dyson/Core/Process/`](../Dyson/Core/Process/) | 9 | 573 | Kolmogorov consistency, existence, uniqueness, and translation invariance of the infinite-volume clock measure $\mu$. |
| [`Dyson/Core/Ergodic/`](../Dyson/Core/Ergodic/) | 6 | 403 | $L^1$ convergence of $d\mathbb{Z}^3$ box averages and sublattice ergodicity of $\mu$. |
| [`Dyson/Core/Ledger/`](../Dyson/Core/Ledger/) | 9 | 770 | Stepwise tracking of lifted vertices along refined time bins. |
| [`Dyson/Core/Bins/`](../Dyson/Core/Bins/) | 12 | 918 | Dyadic bin refinements and multiple-mark collision probability bounds. |
| [`Dyson/Core/Boundary/`](../Dyson/Core/Boundary/) | 12 | 930 | Boundary spots and local coordinate embeddings from $\mathbb{Z}^3$ to $\Lambda_L$. |
| [`Dyson/Core/OrbitLaw/`](../Dyson/Core/OrbitLaw/) | 10 | 953 | Almost-sure stabilization to a bijection $p_\omega$ and non-periodic vertex density $2 m(s)$ (`OrbitLaw.C8`). |
| [`Dyson/Core/Labels/`](../Dyson/Core/Labels/) | 8 | 624 | Joint local convergence of clocks and exposed-site indicators under $h \downarrow 0$, $h V \to \infty$ (`Labels.C7`). |
| [`Dyson/Core/Located/`](../Dyson/Core/Located/) | 7 | 526 | Positive-field joint local convergence of clocks and exposed marks. |
| [`Dyson/Core/Refresh/`](../Dyson/Core/Refresh/) | 10 | 823 | Refreshed hole-to-hole clock process leaving exposed bonds fixed. |
| [`Dyson/Core/Pointed/`](../Dyson/Core/Pointed/) | 20 | 1,533 | Discounted corrector equation $F = b + z U F$, variational identity `K2`, fixed $h$ limit `K11`, and joint outward/inward filter. |
| [`Dyson/Core/Exception/`](../Dyson/Core/Exception/) | 10 | 582 | Vanishing transverse response on high-exposure exceptional events via half-field comparison. |
| [`Dyson/Core/Watch/`](../Dyson/Core/Watch/) | 14 | 1,037 | Localized witness selection for hole representatives. |
| [`Dyson/Core/Shelves/`](../Dyson/Core/Shelves/) | 9 | 660 | Localized shelf partitions supporting representative selection. |
| [`Dyson/Core/Extension/`](../Dyson/Core/Extension/) | 7 | 574 | Extension of potentials from holes to all sites with $O_s(\eta^{1/4})$ error (`K5`). |
| [`Dyson/Core/Islands/`](../Dyson/Core/Islands/) | 9 | 881 | Connected-component displacement decompositions inside exposed/unexposed islands. |
| [`Dyson/Core/Journey/`](../Dyson/Core/Journey/) | 12 | 1,065 | Multi-step journey variance and displacement bounds along refreshed clocks. |
| [`Dyson/Core/Dyadic/`](../Dyson/Core/Dyadic/) | 9 | 738 | Dyadic-scale moment bounds for extended currents. |
| [`Dyson/Core/TraceLimit/`](../Dyson/Core/TraceLimit/) | 5 | 466 | Ultralimit dual functional $\delta$ for corrector gradients and harmonicity on start-only tests (`K6`). |
| [`Dyson/Core/Probe/`](../Dyson/Core/Probe/) | 6 | 718 | Centered multi-step probe algebra and variance accounting. |
| [`Dyson/Core/Smooth/`](../Dyson/Core/Smooth/) | 8 | 816 | Ergodic sublinear growth of extended corrector increments. |
| [`Dyson/Core/Tie/`](../Dyson/Core/Tie/) | 6 | 662 | Continuous edge-weight local connectivity thresholds without continuity assumptions. |
| [`Dyson/Core/Reach/`](../Dyson/Core/Reach/) | 5 | 427 | Short-range reachability between hole representatives. |
| [`Dyson/Core/Traverse/`](../Dyson/Core/Traverse/) | 4 | 393 | Local path traversal bounds along high-probability transitions. |
| [`Dyson/Core/Enclosure/`](../Dyson/Core/Enclosure/) | 7 | 758 | Discounted return-trace lower bounds guaranteeing local connectivity. |
| [`Dyson/Core/Rough/`](../Dyson/Core/Rough/) | 4 | 475 | Coarse truncation bounds for $n = R^2$ step sums. |
| [`Dyson/Core/Escape/`](../Dyson/Core/Escape/) | 7 | 713 | Uniqueness of the harmonic corrector gradient on all bounded local one-step observables (`Escape.K8`). |
| [`Dyson/Core/Limit/`](../Dyson/Core/Limit/) | 10 | 1,163 | Single cluster point for $T$ and equality of $\lim_L (3/2) A_L$ with $\lim_{h \downarrow 0} \lim_L R_y(h V)$. |
| [`Dyson/Core/Vector/`](../Dyson/Core/Vector/) | 6 | 499 | Lifted height-vector shifts along $(1, 1, 1)$. |
| [`Dyson/Core/Conduct/`](../Dyson/Core/Conduct/) | 7 | 429 | Core-only proof of strict positivity $K_\infty(\beta, t_{\mathrm{x}}) > 0$ independent of low-temperature expansions. |

## 5. Low-temperature magnetization, two-tag scattering, and numerical certificates

*108 files, 11,756 lines.*

| Directory / group | Files | Lines | Role |
| --- | ---: | ---: | --- |
| [`Dyson/Thermal/`](../Dyson/Thermal/) | 12 | 981 | Simple cubic heat kernel, return/bond-difference series, Riemann $\zeta(5/2)$ integer/tail certificates, and closed interval of width $10^{-20}$ on $C_{\mathrm{spin}}$. |
| [`Dyson/Bloch/`](../Dyson/Bloch/) | 52 | 4,782 | Double-commutator tangent lower bound, two-sided $r$-period smoothed upper bound, and Bloch expansion `D1_strong` ($43/16$), `D1`, `D2` ($66/25$). |
| [`Dyson/Scattering/`](../Dyson/Scattering/) | 19 | 3,723 | Punctured-lattice two-tag occupation identity $1 + 2 G = Q$, Watson moment recurrence, 256-row integer witness (`Rows`), degree-18 adjoint certificates (`CertU`, `CertV`), and closed interval of width $10^{-20}$ on $Q$. |
| [`Dyson/Collision/`](../Dyson/Collision/) | 13 | 1,114 | Coupled vs. independent two-tag shared-bond generator difference, dipole cancellations, and axial occupation-time remainder bounds. |
| [`Dyson/Gas/`](../Dyson/Gas/) | 12 | 1,156 | Prior two-tag covariance $P_J$ on finite tori matching $-s Q \sum_{r=1}^J z^r B(r s)$ up to $O(s^{-13/8})$ plus vanishing mesh/volume terms. |

## 6. Interacting discrete clocks, displacement variance, and Dyson stiffness expansion

*362 files, 34,125 lines.*

| Directory / group | Files | Lines | Role |
| --- | ---: | ---: | --- |
| [`Dyson/Growth/`](../Dyson/Growth/) | 3 | 248 | Asymptotic exponent predicate `Growth.Size` and algebra for power-law error tracking. |
| [`Dyson/Screen/`](../Dyson/Screen/) | 17 | 1,498 | Single-bond discrete-time mesh approximation and convergence `Grid.M2` to the physical transverse response. |
| [`Dyson/Entry/`](../Dyson/Entry/) | 9 | 701 | Entry-time bookkeeping on single-bond discrete meshes. |
| [`Dyson/Information/`](../Dyson/Information/) | 9 | 732 | Exposed-load census and half-period clock information records. |
| [`Dyson/Puncture/`](../Dyson/Puncture/) | 17 | 1,555 | Vertex-deletion comparisons for up to two distinguished tags. |
| [`Dyson/Tracks/`](../Dyson/Tracks/) | 8 | 543 | Finite-tag trajectory coupling between punctured and full networks. |
| [`Dyson/Visit/`](../Dyson/Visit/) | 3 | 356 | Transition-kernel visit comparisons on refreshed single-bond meshes. |
| [`Dyson/Land/`](../Dyson/Land/) | 6 | 669 | Landing-distribution localization for refreshed one-period displacements. |
| [`Dyson/Reservoir/`](../Dyson/Reservoir/) | 8 | 647 | Reservoir credit bounds for accumulated inflows across discrete steps. |
| [`Dyson/Drag/`](../Dyson/Drag/) | 3 | 356 | Signed displacement lag correlations and distant-site contributions. |
| [`Dyson/Speed/`](../Dyson/Speed/) | 4 | 466 | Speed and expense bounds controlling drift tails across single-bond grids. |
| [`Dyson/Rotation/`](../Dyson/Rotation/) | 7 | 484 | Time-cyclic rotation symmetry of periodic discrete-mesh laws. |
| [`Dyson/Census/`](../Dyson/Census/) | 12 | 1,263 | One-period local environment frequencies and good-site counts. |
| [`Dyson/Palm/`](../Dyson/Palm/) | 7 | 770 | Palm cross-section measures conditioned on a specified bond mark. |
| [`Dyson/Shell/`](../Dyson/Shell/) | 6 | 694 | Shell-localized Palm estimates controlling multi-leg residuals. |
| [`Dyson/Energy/`](../Dyson/Energy/) | 14 | 1,494 | One-period squared-displacement expansion into single-leg, multi-leg, and discretization terms. |
| [`Dyson/Stride/`](../Dyson/Stride/) | 27 | 2,279 | Half-period cofactor expansion, one-sided deficit (`D12_lower`), and two-sided bounded-test transfer (`D13`). |
| [`Dyson/Redraw/`](../Dyson/Redraw/) | 6 | 596 | Resampling comparisons connecting exposed single-leg terms to prior expectations. |
| [`Dyson/Truncate/`](../Dyson/Truncate/) | 9 | 1,044 | Diffusive-scale truncation of single-leg displacements and selection bounds. |
| [`Dyson/Pause/`](../Dyson/Pause/) | 9 | 1,037 | Stationary mid-period splitting of one-period trajectories. |
| [`Dyson/Crossing/`](../Dyson/Crossing/) | 8 | 978 | Bound `Crossing.M5` ($s^{-161/100}$) on the signed product of pre- and post-cut drifts. |
| [`Dyson/Channel/`](../Dyson/Channel/) | 7 | 728 | Channel decomposition of refreshed transitions between low-exposure regions. |
| [`Dyson/Cuts/`](../Dyson/Cuts/) | 6 | 716 | Temporal cut-shift identities for spatial current pairings. |
| [`Dyson/Distant/`](../Dyson/Distant/) | 8 | 852 | Distant-leg decay estimates for non-adjacent current interactions. |
| [`Dyson/Flat/`](../Dyson/Flat/) | 6 | 458 | Flat-box averaging inequalities for localized current blocks. |
| [`Dyson/Flood/`](../Dyson/Flood/) | 11 | 858 | High-exposure cluster flooding bounds. |
| [`Dyson/Grain/`](../Dyson/Grain/) | 5 | 571 | Coarse-graining error bounds between adjacent dyadic boxes. |
| [`Dyson/Calm/`](../Dyson/Calm/) | 4 | 492 | Calm-environment stability bounds for refreshed transition rows. |
| [`Dyson/Alarm/`](../Dyson/Alarm/) | 5 | 541 | Alarm events marking rare high-exposure anomalies. |
| [`Dyson/Ramp/`](../Dyson/Ramp/) | 8 | 809 | Connecting arbitrary vertices to low-exposure regions via local ramps. |
| [`Dyson/Contact/`](../Dyson/Contact/) | 9 | 620 | Second and fourth moment bounds for spatially averaged currents. |
| [`Dyson/Link/`](../Dyson/Link/) | 13 | 1,244 | Cost of extending hole-supported test functions across exposed sites. |
| [`Dyson/Pool/`](../Dyson/Pool/) | 11 | 1,026 | Spatial weights and test-function pools for dual-norm bounds. |
| [`Dyson/Return/`](../Dyson/Return/) | 14 | 1,356 | Signed-sum cancellation of extension residuals via island return potentials. |
| [`Dyson/Patch/`](../Dyson/Patch/) | 6 | 626 | Diffusive-scale patch construction for test-function smoothing. |
| [`Dyson/Blur/`](../Dyson/Blur/) | 3 | 316 | Variation estimates for diffusively blurred test functions. |
| [`Dyson/Flow/`](../Dyson/Flow/) | 6 | 624 | Sub-interval drift and local exchange-count identities. |
| [`Dyson/Incoming/`](../Dyson/Incoming/) | 8 | 759 | Error of replacing arrival transition rows by local neighborhood averages. |
| [`Dyson/Static/`](../Dyson/Static/) | 10 | 1,021 | Identities equating time-shifted drifts with spatially averaged currents. |
| [`Dyson/Scales/`](../Dyson/Scales/) | 9 | 852 | Dyadic spatial-scale telescoping yielding the dual-norm estimate `Scales.estimate`. |
| [`Dyson/Lag/`](../Dyson/Lag/) | 11 | 664 | Time-reversal and energy pairing proving the all-lag bound `Lag.M4` ($\lvert \langle b^{\mathrm{r}}, v \rangle \rvert \le s^{-161/100} + s^{-33/20}$). |
| [`Dyson/Influx/`](../Dyson/Influx/) | 3 | 238 | Summation tail bounds beyond $J_s = \lceil s^4 \rceil$ periods. |
| [`Dyson/Stiff/`](../Dyson/Stiff/) | 7 | 344 | Refreshed stiffness balance, error budget aggregation, ordered limits ($\Delta \downarrow 0$, $L \to \infty$, $h \downarrow 0$), and final physical theorems `M1`, `M10`, and `coefficient`. |

## Key entry declarations

| Declaration | File | Role |
| --- | --- | --- |
| `Heisenberg.exchange_clocks` | [`Solution.lean`](../Solution.lean) | Finite-volume interchange representation and common zero-field response |
| `Heisenberg.spontaneous_order` | [`Solution.lean`](../Solution.lean) | Pressure limit, right derivative, $m(s) > 0$, box/radius/long-cycle tails |
| `Heisenberg.stationary_clocks` | [`Solution.lean`](../Solution.lean) | Unique $d\mathbb{Z}^3$-ergodic infinite-volume clock measure and density $2 m(s)$ |
| `Heisenberg.winding_limit` | [`Solution.lean`](../Solution.lean) | $B_L \to 0$ and agreement/positivity of the two stiffness limits |
| `Heisenberg.bloch_law` | [`Solution.lean`](../Solution.lean) | Magnetization deficit expansion through $s^{-5/2}$ with remainder $O(s^{-66/25})$ |
| `Heisenberg.two_tag_scattering` | [`Solution.lean`](../Solution.lean) | Two-tag occupation identity $1 + 2 G = Q$ and intervals of width $10^{-20}$ |
| `Heisenberg.dyson_stiffness` | [`Solution.lean`](../Solution.lean) | Spin stiffness expansion and direct $Q$-isolation ($\le s^{-13/5}$) |
| `Dyson.Core.bulk` | [`Dyson/Core.lean`](../Dyson/Core.lean) | Self-contained fixed-temperature core bundle (`809` modules) |
| `Dyson.Bloch.D1_strong` | [`Dyson/Bloch/Magnet.lean`](../Dyson/Bloch/Magnet.lean) | Sharper $s^{-43/16}$ magnetization-to-return-sum comparison |
| `Dyson.Cubic.Q_twoTag`, `Q_interval` | [`Dyson/Scattering/TwoTag.lean`](../Dyson/Scattering/TwoTag.lean) | Punctured-lattice two-tag identity and width $10^{-20}$ enclosure of $Q$ |
| `Dyson.Thermal.spin_interval` | [`Dyson/Thermal/Coefficients.lean`](../Dyson/Thermal/Coefficients.lean) | Width $10^{-20}$ enclosure of $C_{\mathrm{spin}}$ |
| `Dyson.Stiff.M1`, `M10`, `coefficient` | [`Dyson/Stiff/Physical.lean`](../Dyson/Stiff/Physical.lean) | Physical Dyson spin-stiffness expansions |
