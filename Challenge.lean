module
public import Mathlib

/-!
# The spin-1/2 simple cubic Heisenberg ferromagnet

Each undirected bond has one positive orientation. Spins have magnetic
charge ±1/2 and the twists use Pauli matrices. The dimensionless field h
is inserted once at the seam. The exchange time is s = β t. Limits in
volume use all even side lengths starting at four.
-/

@[expose] public section
noncomputable section
namespace Heisenberg
open Matrix Filter Topology NormedSpace MeasureTheory
open scoped Classical

abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Edge (L : ℕ) := Site L × Fin 3
abbrev Spin (L : ℕ) := Site L → Bool
abbrev Op (L : ℕ) := Matrix (Spin L) (Spin L) ℂ
abbrev Two := Matrix Bool Bool ℂ
def side (n : ℕ) := 2*(n+2)
instance (n : ℕ) : NeZero (side n) := ⟨Nat.mul_ne_zero (Nat.succ_ne_zero 1) (Nat.succ_ne_zero (n+1))⟩
def charge (b : Bool) : ℝ := if b then 1 else -1
def Y : Two := of fun i j => if i = j then 0 else if i then -Complex.I else Complex.I

section Finite
variable {L : ℕ} [NeZero L]
def tip (e : Edge L) := e.1 + Pi.single e.2 1
def perm (e : Edge L) := Equiv.swap e.1 (tip e)
def step (e : Edge L) (i : Site L) : ℤ :=
  let a : ℤ := if e.2 = 0 then 1 else 0
  (if i = e.1 then a else 0) - (if i = tip e then a else 0)
def P (e : Edge L) : Op L := of fun τ σ => if τ = σ ∘ perm e then 1 else 0
def mag (σ : Spin L) : ℝ := (∑ i, charge (σ i))/2
def field (L : ℕ) [NeZero L] (h : ℂ) : Op L := diagonal fun σ => Complex.exp (h * mag σ)
def vacuum (L : ℕ) [NeZero L] (s : ℝ) := Real.exp (-(Fintype.card (Edge L)*s : ℝ))
def tensor (A : Site L → Two) : Op L := of fun σ τ => ∏ i, A i (σ i) (τ i)
def H (L : ℕ) [NeZero L] (t : ℝ) : Op L := (-(t:ℂ)) • ∑ e : Edge L, P e
def phase (L : ℕ) (θ : ℂ) := Complex.I * θ / L
def Hz (L : ℕ) [NeZero L] (t : ℝ) (θ : ℂ) : Op L :=
  (-(t:ℂ)) • ∑ e : Edge L, of fun τ σ => if τ = σ ∘ perm e then
    Complex.exp (phase L θ * ((∑ i, charge (σ i)*(step e i:ℝ) : ℝ):ℂ)) else 0
def Hy (L : ℕ) [NeZero L] (t : ℝ) (θ : ℂ) : Op L :=
  (-(t:ℂ)) • ∑ e : Edge L, P e * tensor (fun i => exp ((phase L θ * step e i) • Y))
def Z (β t : ℝ) (B T : Op L) := (vacuum L (β*t):ℂ) * trace (B * exp ((-(β:ℂ)) • T))
def curvature (L : ℕ) (β : ℝ) (f : ℝ → ℂ) :=
  (-iteratedDeriv 2 f 0 / f 0).re / (β*L)
def response (T : ℝ → ℂ → Op L) (β t c : ℝ) :=
  curvature L β fun θ => Z β t (field L (↑(c / (L:ℝ)^3))) (T t θ)

/- The integrated independent rate-one clocks give this weight to each
chronological word of n marks, including the empty word. -/
abbrev History (L : ℕ) := Σ n : ℕ, Fin n → Edge L
abbrev Move (L : ℕ) := Equiv.Perm (Site L) × (Site L → ℤ)
def path : (n : ℕ) → (Fin n → Edge L) → Move L
  | 0, _ => (1,fun _ => 0)
  | n+1, w =>
    let p := path n (fun i => w i.succ)
    ((perm (w 0)).trans p.1,fun i => step (w 0) i + p.2 (perm (w 0) i))
def run (ω : History L) := path ω.1 ω.2
def Cycle (a : Move L) := Quotient (Equiv.Perm.SameCycle.setoid a.1)
instance (a : Move L) : DecidableEq (Cycle a) := Classical.decEq _
instance (a : Move L) : Fintype (Cycle a) := by unfold Cycle; exact Fintype.ofFinite _
def orbit (a : Move L) (i : Site L) : Cycle a := Quotient.mk _ i
def members (a : Move L) (c : Cycle a) := {i : Site L // orbit a i = c}
instance (a : Move L) (c : Cycle a) : Fintype (members a c) := by unfold members; infer_instance
def len (a : Move L) (c : Cycle a) := Fintype.card (members a c)
def wind (a : Move L) (c : Cycle a) := (∑ i : members a c, a.2 i.val) / (L:ℤ)
def prior (s : ℝ) (ω : History L) := vacuum L s * (s^ω.1/ω.1.factorial)
def mass (s : ℝ) (ω : History L) := prior s ω * (2:ℝ)^Fintype.card (Cycle (run ω))
def norm (L : ℕ) [NeZero L] (s : ℝ) := ∑' ω : History L, mass s ω
def law (s : ℝ) (ω : History L) := mass s ω / norm L s
def A (L : ℕ) [NeZero L] (β t : ℝ) :=
  (∑' ω : History L, law (β*t) ω * ∑ c, (wind (run ω) c : ℝ)^2) / (β*L)
end Finite

/- Magnetization is a right derivative after the volume limit.
   The two definitions of the stiffness will be shown to agree. -/
def Mz (L : ℕ) [NeZero L] : Op L := diagonal fun σ => (mag σ : ℂ)
def exponent (L : ℕ) [NeZero L] (s h : ℝ) :=
  (h:ℂ) • Mz L + (s:ℂ) • ∑ e : Edge L, P e
def density (L : ℕ) [NeZero L] (s h : ℝ) := Real.log (trace (exp (exponent L s h))).re / (L:ℝ)^3
def pressure (s h : ℝ) := limUnder atTop fun n => density (side n) s h
def phi (s h : ℝ) := pressure s h - pressure s 0
def m (s : ℝ) := derivWithin (phi s) (Set.Ioi 0) 0
def K (β t : ℝ) := limUnder atTop fun n => 3/2 * A (side n) β t
def transverse (β t h : ℝ) := limUnder atTop fun n =>
  response (Hy (side n)) β t (h*(side n:ℝ)^3)

section Tails
variable {L : ℕ} [NeZero L]
def prob {α : Type} (w : α → ℝ) (E : Set α) := ∑' x, E.indicator w x
def long (ω : History L) (r : ℕ) :=
  (∑ c, if r ≤ len (run ω) c then (len (run ω) c : ℝ) else 0) / Fintype.card (Site L)
def spinLaw (s : ℝ) (σ : Spin L) :=
  (∑' ω : History L, if σ ∘ (run ω).1.symm = σ then prior s ω else 0) / norm L s
def tail (s : ℝ) (f : Site L → ℝ) (t : ℝ) :=
  prob (spinLaw s) {σ | t < |(∑ i, f i * charge (σ i))/2|}
def test (R : ℕ) (f : Site L → ℝ) : Prop :=
  (∀ i, |f i| ≤ 1) ∧ ∃ U : Finset (Finset (Site L)),
    (∀ g : Site L → ℝ, ∑ D ∈ U, ∑ i ∈ D, g i = ∑ i, g i) ∧
    (∀ D ∈ U, (R:ℝ)^3/8 ≤ D.card) ∧
    (∀ D ∈ U, ∀ x ∈ D, ∀ y ∈ D, ∃ v : Fin 3 → ℤ,
      (∀ j, |v j| ≤ 4*R) ∧ x + (fun j => (v j : ZMod L)) = y) ∧
    (∀ D ∈ U, ∑ i ∈ D, f i = 0)

/- The total spin J comes from the spectrum of S² = S⁻S⁺ + Mz² + Mz.
   The level J selects the highest weight for the longitudinal response B. -/
def copies (L : ℕ) [NeZero L] (D : Two) :=
  ∑ i : Site L, tensor fun j => if j = i then D else 1
def casimir (L : ℕ) [NeZero L] :=
  copies L (of fun i j => if i = false ∧ j = true then 1 else 0) *
  copies L (of fun i j => if i = true ∧ j = false then 1 else 0) + Mz L * Mz L + Mz L
def J (r : ℝ) := (Real.sqrt (1+4*r)-1)/2
def cut (d : Spin L → ℝ) (r : ℝ) : Op L := diagonal fun σ => if d σ = r then 1 else 0
def radii (L : ℕ) [NeZero L] :=
  if h : (casimir L).IsHermitian then Finset.univ.image h.eigenvalues else ∅
def sphere (L : ℕ) [NeZero L] (r : ℝ) : Op L :=
  if h : (casimir L).IsHermitian then
    h.eigenvectorUnitary.val * cut h.eigenvalues r * star h.eigenvectorUnitary.val else 0
def radiusTail (L : ℕ) [NeZero L] (s d : ℝ) :=
  let W := exp (exponent L s 0)
  ∑ r ∈ radii L, if d < |J r / (L:ℝ)^3 - m s| then
    (trace (sphere L r * W)).re / (trace W).re else 0
def B (L : ℕ) [NeZero L] (s : ℝ) :=
  ∑ r ∈ radii L, (2*J r+1) *
    ((-iteratedDeriv 2 (fun θ : ℝ => Z 1 s (sphere L r * cut mag (J r)) (Hz L s θ)) 0).re /
      ((L:ℝ)*norm L s))
end Tails

/- Cubic cosine transform, simple walk and the two labelled spins.
   On an adjacent pair the bond shared by the tags rings only once. -/
open Real (cos)
open scoped Real
abbrev Wave := ℝ × ℝ × ℝ
abbrev Point := ℤ × ℤ × ℤ
def arc := volume.restrict (Set.Ioc (0:ℝ) π)
def cube := arc.prod (arc.prod arc)
def mean (f : Wave → ℝ) := (∫ k, f k ∂cube)/π^3
def D (k : Wave) := 3 - (cos k.1 + cos k.2.1 + cos k.2.2)
def heat (t : ℝ) (p : Point) := mean fun k =>
  cos (p.1*k.1)*cos (p.2.1*k.2.1)*cos (p.2.2*k.2.2)*Real.exp (-2*t*D k)
def east : Point := (1,0,0)
def gap (t : ℝ) := heat t 0 - heat t east
def n (s : ℝ) := ∑' i : ℕ, heat (((i:ℝ)+1)*s) 0
def bond (s : ℝ) := ∑' i : ℕ, gap (((i:ℝ)+1)*s)
def I := 3 * mean (fun k => 1/D k) - 1
def x := mean fun k => ((cos k.1-cos k.2.1)^2/2)/D k
def Q := 1 + 2/3*I + 4*x/(3*(1-x))
def dirs : Finset Point := {east,-east,(0,1,0),-(0,1,0),(0,0,1),-(0,0,1)}
def transition (f : Point → Point → ℝ) (a b : Point) := f a b +
  (∑ v ∈ dirs, if a+v = b then f b a - f a b else f (a+v) b + f a (b-v) - 2*f a b)/12
def δ (a : Point) : ℝ := if a = 0 then 1 else 0
def axial (a b : Point) := δ (a-b+east) + δ (a-b-east)
def visit (a b : Point) (t : ℝ) :=
  ∑' i : ℕ, Real.exp (-(12*t))*((12*t)^i/i.factorial) * transition^[i] axial a b
def G := ∫ t in Set.Ioi (0:ℝ), visit east 0 t + visit (-east) 0 t
def ζ (a : ℝ) := (riemannZeta (a:ℂ)).re
def volumeFactor := (4*π)^(3/2:ℝ)
def first := ζ (3/2)/volumeFactor
def second := 3/16*ζ (5/2)/volumeFactor
def scattering := -Q*ζ (5/2)/(2*volumeFactor)
def spin := -2*(3/16+Q/4)*ζ (5/2)/volumeFactor

/-- The ordered twist trace, zero-field clock probability, and the
    common second response in the two spin directions. -/
def Exchange : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ β t : ℝ, 0 < β → 0 < t →
    Hz L t 0 = H L t ∧ Hy L t 0 = H L t ∧
    (∀ h : ℝ, exponent L (β*t) h = (h:ℂ) • Mz L + (-(β:ℂ)) • H L t) ∧
    HasSum (prior (L:=L) (β*t)) 1 ∧ HasSum (law (L:=L) (β*t)) 1 ∧
    (norm L (β*t):ℂ) = (vacuum L (β*t):ℂ) * trace (exp ((-(β:ℂ)) • H L t)) ∧
    (∀ h θ : ℂ, HasSum (fun j : ℕ =>
      ((vacuum L (β*t)*((β*t)^j/j.factorial) : ℝ) : ℂ) *
        ∑ w : Fin j → Edge L, ∏ c : Cycle (path j w),
          let u := h * len (path j w) c / 2 + Complex.I * θ * wind (path j w) c
          Complex.exp u + Complex.exp (-u)) (Z β t (field L h) (Hz L t θ))) ∧
    response (Hz L) β t 0 = A L β t ∧ response (Hy L) β t 0 = A L β t ∧
    HasSum (fun ω : History L => law (β*t) ω *
      ∑ c, ((wind (run ω) c : ℝ)/Real.sqrt (β*L))^2) (A L β t)

/-- The all-scale and fixed-exponent versions of the box bound. -/
def Concentration (s : ℝ) : Prop :=
  ∃ C > 0, ∃ N ≥ 4, ∀ (L : ℕ) [NeZero L] (R : ℕ), N ≤ R → R ≤ L →
    ∀ f : Site L → ℝ, test R f →
    (∀ b : ℝ, 0 < b → b < 1 → 1 ≤ b^4*R →
      tail s f (C*(L:ℝ)^3/Real.log (1/b)) ≤ 2*Real.exp (-(b^2*(L:ℝ)^3/R^2))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → tail s f (2*C*(L:ℝ)^3/(ε*Real.log R)) ≤
      2*Real.exp (-((L:ℝ)^3/(R:ℝ)^((2:ℝ)+ε))))

/-- Long-cycle mass is measured as a fraction of all sites. -/
def LongMass (s : ℝ) : Prop := ∀ ε > 0,
  (∃ C > 0, ∃ c > 0, ∀ᶠ j in atTop, ∀ r : ℕ, 0 < r →
    prob (law (L:=side j) s) {ω | long ω r < 2*m s - ε} ≤
      C*Real.exp (-c*min (side j:ℝ) ((side j:ℝ)^3/r))) ∧
  (∃ c > 0, ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ᶠ j in atTop, ∀ r ≥ r₀,
    prob (law (L:=side j) s) {ω | 2*m s + ε < long ω r} ≤ Real.exp (-c*(side j:ℝ)^3))

def Order : Prop :=
  (∀ s h : ℝ, Tendsto (fun j => density (side j) s h) atTop (𝓝 (pressure s h))) ∧
  (∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (phi s) (m s) (Set.Ioi 0) 0) ∧
  (∀ (L : ℕ) [NeZero L], (casimir L).IsHermitian) ∧
  ∀ᶠ s : ℝ in atTop, 0 < m s ∧ Concentration s ∧ LongMass s ∧
    ∀ d > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ j in atTop,
      radiusTail (side j) s d ≤ C*Real.exp (-c*(side j:ℝ))

/-- Every inner volume limit is at a fixed temperature and field. -/
def Winding : Prop :=
  ∀ᶠ s : ℝ in atTop, Tendsto (fun j => B (side j) s) atTop (𝓝 0) ∧
    ∀ β t : ℝ, 0 < β → 0 < t → β*t = s →
    0 < K β t ∧ Tendsto (fun j => 3/2*A (side j) β t) atTop (𝓝 (K β t)) ∧
    (∀ h ∈ Set.Ioc (0:ℝ) 1, Tendsto (fun j =>
      response (Hy (side j)) β t (h*(side j:ℝ)^3)) atTop (𝓝 (transverse β t h))) ∧
    Tendsto (transverse β t) (𝓝[>] 0) (𝓝 (K β t))

def Bloch : Prop := ∃ C > 0, ∀ᶠ s : ℝ in atTop,
  Summable (fun i : ℕ => heat (((i:ℝ)+1)*s) 0) ∧
  Summable (fun i : ℕ => gap (((i:ℝ)+1)*s)) ∧
  |1/2-m s-n s| ≤ C/s^(66/25:ℝ) ∧
  |1/2-m s-(first/s^(3/2:ℝ)+second/s^(5/2:ℝ))| ≤ C/s^(66/25:ℝ)

/-- The threshold in s is independent of how s is split into β and t. -/
def DysonSeries : Prop := ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, 0 < β → 0 < t → β*t = s →
  0 < K β t ∧
  |K β t/(2*t)-(1-2*n s-2*Q*bond s)| ≤ 1/s^(13/5:ℝ) ∧
  |K β t/(2*t)-(2*m s-2*Q*bond s)| ≤ 1/s^(13/5:ℝ) ∧
  |2-K β t/t-(4*(1/2-m s)+(Q*ζ (5/2)/volumeFactor)/s^(5/2:ℝ))| ≤ 1/s^(13/5:ℝ) ∧
  |K β t/(2*t)-(1-2*first/s^(3/2:ℝ)+spin/s^(5/2:ℝ))| ≤ 1/s^(13/5:ℝ)

def TwoTags : Prop :=
  Integrable (fun k => 1/D k) cube ∧ 0 < x ∧ x < 1 ∧
  (∀ a b, a ≠ b → ∀ t ≥ 0, 0 ≤ visit a b t ∧ visit a b t ≤ 1) ∧
  IntegrableOn (fun t => visit east 0 t + visit (-east) 0 t) (Set.Ioi 0) ∧
  1 + 2*G = Q ∧
  1.64739265821251824292 ≤ Q ∧ Q ≤ 1.64739265821251824293 ∧ scattering < 0 ∧
  -0.03609781634012143635 ≤ spin ∧ spin ≤ -0.03609781634012143634

/- Cylinder observations of the clocks. A key records whether a bond
has a mark in one of q equal intervals, for arbitrary q ≥ 1. The lifted
permutation is read by refining dyadic bins, moving once on each alert. -/
abbrev Vertex := Fin 3 → ℤ
abbrev Bond := Vertex × Fin 3
abbrev Bin := Σ j : ℕ, Fin (j+1)
abbrev Ω := Bond × Bin → Bool
abbrev Room (L q : ℕ) := Equiv.Perm (Site L) × Finset (Fin q × Edge L)
def bin {q : ℕ} (k : ℕ) [NeZero k] (i : Fin q) : Fin k :=
  if h : k ∣ q then (i.cast (Nat.mul_div_cancel' h).symm).divNat else 0
def read {L q : ℕ} (u : Room L q) (a : Bond × Bin) : Bool :=
  decide ((a.2.2,((fun j => (a.1.1 j : ZMod L)),a.1.2)) ∈
    u.2.image fun w => (bin (a.2.1+1) w.1,w.2))
def update {L q : ℕ} (i : Fin q) (e : Edge L) (u : Room L q) : Room L q :=
  (perm e * u.1,insert (i,e) u.2)
def colors {L : ℕ} [NeZero L] (p : Equiv.Perm (Site L)) :=
  ∑ V : Finset (Site L), if V.image p = V then (1:ℝ) else 0
open scoped Matrix.Norms.Operator
def evolve {α E : Type} [Fintype α] [DecidableEq α] [Fintype E] (t : ℝ) (U : E → α → α) :=
  exp (t • ∑ e : E, (of (fun a b => if U e a = b then (1:ℝ) else 0)-1))
def observe (L q : ℕ) [NeZero L] (s : ℝ) (F : Ω → ℝ) :=
  let T := List.ofFn fun i : Fin q => evolve (s/q) (update (L:=L) i)
  (T.prod *ᵥ (fun u => colors u.1 * F (read u))) (1,∅) / norm L s
def translate (v : Vertex) (ω : Ω) (i : Bond × Bin) := ω ((v+i.1.1,i.1.2),i.2)
def ray (v : Vertex) (d : Fin 3 × Bool) :=
  Function.update v d.1 (if d.2 then v d.1+1 else v d.1-1)
def move (f : Bond → Prop) (v : Vertex) :=
  if h : ∃ d : Fin 3 × Bool, f ((if d.2 then v else ray v d),d.1) then ray v h.choose else v
def follow {q : ℕ} (f : Fin q → Bond → Prop) (v : Vertex) : ℕ → Vertex
  | 0 => v
  | i+1 => if h : i < q then move (f ⟨i,h⟩) (follow f v i) else v
def view (ω : Ω) (v : Vertex) (n : ℕ) :=
  let j := 2^n-1
  follow (q:=j+1) (fun i e => ω (e,⟨j,i⟩)) v (j+1)
def ClockLimit (s : ℝ) (μ : ProbabilityMeasure Ω) :=
  ∀ F : Ω → ℝ, (∃ D : Finset (Bond × Bin), ∀ x y : Ω, (∀ i ∈ D, x i = y i) → F x = F y) →
    Tendsto (fun n => observe (side n) n.factorial s F) atTop (𝓝 (∫ ω, F ω ∂(μ : Measure Ω)))
def Clocks : Prop := ∀ᶠ s : ℝ in atTop, ∃ μ : ProbabilityMeasure Ω,
  ClockLimit s μ ∧ (∀ ν, ClockLimit s ν → ν = μ) ∧
  (∀ v, MeasurePreserving (translate v) (μ : Measure Ω) μ) ∧
  (∀ (d : ℕ) [NeZero d] (E : Set Ω), MeasurableSet E →
    (∀ v : Vertex, (translate (d • v) ⁻¹' E) =ᵐ[(μ : Measure Ω)] E) →
    (μ : Measure Ω).real E = 0 ∨ (μ : Measure Ω).real E = 1) ∧
  ∃ p : Ω → Vertex → Vertex, (∀ v, Measurable (fun ω => p ω v)) ∧
    (∀ᵐ ω ∂(μ : Measure Ω), Function.Bijective (p ω) ∧ ∀ v, ∀ᶠ n in atTop, view ω v n = p ω v) ∧
    ∀ v, (μ : Measure Ω).real {ω | v ∉ Function.periodicPts (p ω)} = 2*m s

/- Independent Comparator question only. The proof modules never import this file. -/
private axiom question : Exchange ∧ Order ∧ Clocks ∧ Winding ∧ Bloch ∧ TwoTags ∧ DysonSeries
theorem exchange_clocks : Exchange := question.1
theorem spontaneous_order : Order := question.2.1
theorem stationary_clocks : Clocks := question.2.2.1
theorem winding_limit : Winding := question.2.2.2.1
theorem bloch_law : Bloch := question.2.2.2.2.1
theorem two_tag_scattering : TwoTags := question.2.2.2.2.2.1
theorem dyson_stiffness : DysonSeries := question.2.2.2.2.2.2

end Heisenberg
