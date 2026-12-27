module
public import Dyson.Core.Refresh.Harmonic

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

theorem tally_add (p : ℝ) (a b : PathFn L n) :
    tally p (fun i y => a i y + b i y) = tally p a + tally p b := map_add _ _ _

theorem tally_sub (p : ℝ) (a b : PathFn L n) :
    tally p (fun i y => a i y - b i y) = tally p a - tally p b := map_sub _ _ _

theorem tally_scale (p c : ℝ) (a : PathFn L n) :
    tally p (fun i y => c * a i y) = c * tally p a := map_smul (tally p) c a

theorem tally_zero (p : ℝ) : tally (L:=L) (n:=n) p (fun _ _ => 0) = 0 := map_zero _

theorem tally_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) {a : PathFn L n}
    (ha : ∀ i y, 0 ≤ a i y) : 0 ≤ tally p a :=
  (tally_zero _).symm.le.trans (tally_mono hp ha)

def front (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) : PathFn L n :=
  fun i y => g (jump x B y i)

def normal (g : Site L → ℝ) : PathFn L n := fun i _ => g i

def dist2 (g : Site L → ℝ) := ∑ i, g i^2
def energy (p : ℝ) (v : PathFn L n) := tally p fun i y => (v i y)^2

theorem front_energy (p : ℝ) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) :
    energy p (front x B g) = dist2 g := tally_jump p x B (fun i => g i^2)

theorem normal_energy (p : ℝ) (g : Site L → ℝ) :
    energy p (normal (n:=n) g) = dist2 g := tally_init p (fun i => g i^2)

theorem travel (p : ℝ) (x : Page L n) (B : Finset (Site L)) :
    energy p (delta x B) = 2*work (panel p x B) := by
  change (∑ i, dice p fun y => delta x B i y ^ 2) =
    2*dice p (fun y => work (raw (mix B x y) B))
  rw [← dice_sum p (fun i y => delta x B i y ^ 2),← show
      dice p (fun y => 2*work (raw (mix B x y) B)) =
        2*dice p (fun y => work (raw (mix B x y) B)) from avg_scale _ _ _]
  simp only [raw_work,delta,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem landing (p : ℝ) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) :
    tally p (delta x B * front x B g) = rear (panel p x B) ⬝ᵥ g := by
  have h (i) : rear (panel p x B) i =
      dice p fun y => rear (raw (mix B x y) B) i := rfl
  rw [tally_eq,dotProduct]
  simp only [h,← dice_mul]
  rw [← dice_sum p (delta x B * front x B g),
    ← dice_sum p (fun i y => rear (raw (mix B x y) B) i * g i)]
  congr 1
  funext y
  exact (raw_pair (mix B x y) B g).symm

theorem gain_expression (p z : ℝ) (x : Page L n) (B : Finset (Site L)) :
    gain z (panel p x B) = energy p (delta x B) +
      2*z * tally p (delta x B * front x B (F p z x B)) := by
  rw [travel,landing,F,gain];ring

def corrected (p z : ℝ) (x : Page L n) (B : Finset (Site L)) :=
  delta x B + z • front x B (F p z x B) - normal (F p z x B)

theorem orthogonal (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) (g : Site L → ℝ) :
    tally p (corrected p z x B * normal g) = 0 := by
  apply sum_eq_zero
  intro i _
  change dice p (fun y => corrected p z x B i y * g i) = _
  rw [dice_mul]
  change dice p (delta x B i + z • (fun y => F p z x B (jump x B y i)) -
    (fun _ => F p z x B i)) * _ = _
  rw [map_sub,map_add,map_smul,smul_eq_mul,dice_const]
  change (dice p (delta x B i) + z*P p x B (F p z x B) i - _) * _ = _
  rw [← harmonic hp hz hc,_root_.sub_self,zero_mul]

end Dyson.Core.Refresh
