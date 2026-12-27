module
public import Dyson.Core.Journey.Slope

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open Reach hiding fourth
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}
open Extension (fourth fourth_nn)
variable {D G : Step M → ℝ} {F U : Root M → ℝ}
variable {X Y : ℝ}
open Extension (diff)

def oct (Y : ℝ) := √(√(√Y))
theorem oct_nn (Y : ℝ) : 0 ≤ oct Y := Real.sqrt_nonneg _

theorem oct_scaled (h : 0 ≤ X) (hY : 0 ≤ Y) :
    oct (X*Y^8) = oct X * Y := by
  rw [oct,oct,show 8=2*2*2 from rfl,pow_mul,Real.sqrt_mul h,
    Real.sqrt_sq (by positivity),pow_mul,Real.sqrt_mul (Real.sqrt_nonneg _),
    Real.sqrt_sq (by positivity),Real.sqrt_mul (Real.sqrt_nonneg _),Real.sqrt_sq hY]

def pref (s X : ℝ) := oct (major s 0) * oct X

theorem pref_nn (s X : ℝ) : 0 ≤ pref s X := mul_nonneg (oct_nn _) (oct_nn _)

theorem away (hD : M.flow (fun e => D e^8) ≤ Y)
    (h : ∀ e, G e ≠ 0 → r ≤ steps e) (ha : ∀ e, |G e| ≤ |D e|) :
    fourth M.flow G ≤ pref M.temp Y * ratio^r := by
  let I (e : Step M) := if r ≤ steps e then (1:ℝ) else 0
  have h₁ : M.flow (fun e => I e ^2) ≤ major M.temp 0 * (ratio^r)^8 := by
    simpa only [I,pow_zero,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)] using far_bound M 0 r
  have h₂ : M.flow (fun e => (D e^4)^2) ≤ Y := by simpa only [← pow_mul,Nat.reduceMul] using hD
  have hh := Shelves.schwarz M.flow I (fun e => D e^4) h₁ h₂
  have he : M.flow (fun e => G e^4) ≤ M.flow (fun e => I e * D e^4) := by
    apply M.flow.mono
    intro e
    by_cases hv : G e = 0
    · simp only [hv,zero_pow (by decide : 4 ≠ 0)]
      unfold I;split <;> positivity
    unfold I
    rw [ite_eq_left (h e hv),one_mul,← Even.pow_abs (by decide : Even 4),
      ← Even.pow_abs (by decide : Even 4) (D e)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha e) _
  apply le_trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (he.trans hh)))
  rw [Real.sqrt_mul (Real.sqrt_nonneg _),Real.sqrt_mul (Real.sqrt_nonneg _)]
  change oct (major M.temp 0 * (ratio^r)^8) * oct Y ≤ _
  rw [oct_scaled (major_nn ..) (pow_nonneg ratio_range.1.le _),pref]
  exact le_of_eq (by ring)

def project (D : Step M → ℝ) (a : Root M) := M.Fresh fun y => D (a,y)

theorem project_fourth (D : Step M → ℝ) :
    fourth M.pool (project D) ≤ fourth M.flow D := by
  apply Real.sqrt_le_sqrt; apply Real.sqrt_le_sqrt; rw [flow_eq]
  exact M.pool.mono fun a => fourth_ineq M.Fresh (fun y => D (a,y))

theorem Slope.step (h : Slope F X) (hD : M.flow (fun e => D e^8) ≤ Y)
    (hs : ∀ e, D e ≠ 0 → size v ≤ steps e) :
    M.flow (fun e => |diff v F e.1| * |D e|) ≤
      (3*X*pref M.temp Y) * price v := by
  let G (e) := |D e|
  have he : M.flow (fun e => |diff v F e.1| * |D e|) =
      M.pool (fun a => |diff v F a| * |project G a|) := by
    rw [flow_eq]
    congr 1
    funext a
    have hp : 0 ≤ project G a := M.Fresh.ge fun _ => abs_nonneg _
    rw [abs_of_nonneg hp];exact M.Fresh.scale |diff v F a| (fun y => |D (a,y)|)
  have hf := (project_fourth G).trans (away hD (G:=G) (r:=size v)
    (fun e hx => hs e (abs_ne_zero.mp hx)) (by intro e; simp [G]))
  rw [he]
  apply (h.bound (sized _) _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf h.1) (by positivity))
  unfold price;exact le_of_eq (by ring)

theorem weight_fourth (M : Model) (t : Fin 3) (w : Point) :
    fourth M.pool (weight t w M) ≤ pref M.temp (major M.temp 8)*ratio^size w := by
  apply (project_fourth (signal t w)).trans
  exact away (D:=fun e => (steps e:ℝ)) (moments M 8)
    (fun e h => size_le.mpr (signal_near h)) (by
      intro e;exact (signal_bound ..).trans (le_abs_self _))

end Dyson.Core.Journey
