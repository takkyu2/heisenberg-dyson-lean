module
public import Dyson.Core.Revelation.Tilt

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {t : Trial α Ω} {a : Experiment t} (A : Tilt a) {u y : ℝ}

def ratio (A : Tilt a) (z : ℝ) (B : Finset α) (r : Ω) (y : ℝ) :=
  factorAt A z B r y / factorAt A z B r 0

def unitCost (A : Tilt a) (z : ℝ) (B : Finset α) (r : Ω) (x y : ℝ) :=
  Real.exp (y*x) * ratio A z B r y

def shifted (A : Tilt a) (z y : ℝ) : Data α Ω := fun r B D =>
  unitCost A z B (t.view B r) (shift (a.path r) B - shift (a.path r) D) y

theorem event (a : Experiment t) (B : Finset α) (r : Ω) :
    Closed (a.path (t.view B r)) B ↔ Closed (a.path r) B := by
  unfold Closed
  rw [image_congr (s := B) (fun i hi => a.at_seen B r hi)]

theorem transfer (hz : z ∈ Set.Ico (0:ℝ) 1) (B : Finset α) (y : ℝ) (g : Ω → ℝ) :
    ∑ r, t.wt r * (g (t.view B r) * vacancy (a.path r) z y B) =
      ∑ r, t.wt r * ((g (t.view B r) * ratio A z B (t.view B r) y) * vacancy (a.path r) z 0 B) := by
  have he := A.exact y B (fun r X => g r * detAt B z X) (fun _ => det_probe _ _ _)
  have hf := A.exact 0 B (fun r X => (g r * ratio A z B r y) * detAt B z X)
    (fun _ => det_probe _ _ _)
  apply he.trans
  refine Eq.trans ?_ hf.symm
  refine sum_congr rfl fun r _ => ?_
  change _ * (_ * factorAt A z B (t.view B r) y) =
    _ * ((_ * (factorAt A z B (t.view B r) y / factorAt A z B (t.view B r) 0)) *
      factorAt A z B (t.view B r) 0)
  rw [mul_assoc (g _),div_mul_cancel₀ _ (factor_zero A hz _ _)]

theorem exchange (hz : z ∈ Set.Ico (0:ℝ) 1) (y : ℝ) (f : Finset α → ℝ) :
    (∑ r, t.wt r * duet (a.path r) z y (fun B _ => f B)) =
      ∑ r, t.wt r * duet (a.path r) z 0 (fun B D => f B * shifted A z y r B D) := by
  simp only [duet,domain,sum_filter,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  let g := fun r => if Closed (a.path r) B then
    ∑ D ∈ inside (a.path r) B, f B * (z^B.card *
      Real.exp (y * (shift (a.path r) B - shift (a.path r) D))) else 0
  have he (r) : g (t.view B r) = g r := by
    simp only [g,event,domain_seen,shift_seen a r (Subset.rfl : B ⊆ B)]
    split
    · exact sum_congr rfl fun D hD => by rw [shift_seen a r (mem_filter.mp hD).2]
    rfl
  have ht := transfer A hz B y g
  simp only [he] at ht
  refine Eq.trans ?_ (ht.trans ?_) <;> refine sum_congr rfl fun r _ => ?_ <;>
    dsimp only [g]
  all_goals
    split
    · simp only [Finset.sum_mul,Finset.mul_sum,bet,shifted,unitCost,zero_mul,Real.exp_zero]
      exact sum_congr rfl fun _ _ => by ring
    simp

end Dyson.Core.Revelation
