module
public import Dyson.Truncate.Odds

@[expose] public section
noncomputable section
namespace Dyson.Truncate
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}

def cap (s : ℝ) := √s*(gauge s+topCost s/s)
def chance (s : ℝ) := danger s+exp (-(gauge s))*(1+1)

theorem cap_pos (hs : 0 ≤ s) : 0 ≤ cap s := by
  have := cap_nn hs;have := gauge_nn s;unfold cap;positivity

theorem cap_size : Size (1/2) cap := by
  have hc : Size 0 (fun s => topCost s/s) := by
    simpa using cap_order.div 1
  apply Size.weaken (Size.id.root.mul (gauge_size.sum hc))
  norm_num

theorem chance_fast : Fast chance := danger_fast.sum (decays.mul (Size.const _))

theorem exp_indicator {x b : ℝ} (hs : 0 < s) (hb : b ≤ topCost s) :
    Ledger.one (cap s < |x|) ≤ exp (-(gauge s)) *
      (exp ((√s)⁻¹*x-((√s)⁻¹)^2*b)+exp ((-(√s)⁻¹)*x-(-(√s)⁻¹)^2*b)) := by
  rw [Ledger.one];split
  next h =>
    have h1 : (√s)⁻¹ * cap s = gauge s+topCost s/s := by
      rw [cap,inv_mul_cancel_left₀ (by positivity)]
    have h2 : ((√s)⁻¹)^2*b ≤ topCost s/s := by
      rw [inv_pow,sq_sqrt hs.le,← div_eq_inv_mul]
      gcongr
    have h3 := h.trans_le (le_refl _)
    have h4 := mul_le_mul_of_nonneg_left h3.le (show 0 ≤ (√s)⁻¹ by positivity)
    rw [h1] at h4
    rw [Real.exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_one]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at h4
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le
    rw [abs_of_nonpos hx] at h4
    rw [neg_sq]
    exact le_add_of_nonneg_of_le (exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
  positivity

theorem Fine.cap (hf : Fine μ s) (ht : n*μ.d ≤ s) (x : Site L) :
    μ.run n (fun r => Ledger.one (Truncate.cap s < |fee μ x r|)) ≤ chance s := by
  have h1 := Energy.martingale μ (signal μ) {x} (√s)⁻¹ n
  have h2 := Energy.martingale μ (signal μ) {x} (-(√s)⁻¹) n
  apply le_trans _ (add_le_add (hf.unsafe ht x)
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (exp_pos (-(gauge s))).le))
  rw [← Avg.add,← Avg.scale,← Avg.add]
  apply Mesh.compare;intro r hr
  by_cases hg : safe μ s x r
  · exact le_add_of_nonneg_of_le (one_nn _)
      (exp_indicator (zero_lt_one.trans_le hf.scope.one)
        (on_safe hf.scope (by rwa [duration,hr]) hg))
  rw [show Ledger.one (¬ safe μ s x r) = 1 by simp [Ledger.one,hg]]
  exact le_add_of_le_of_nonneg (one_le _) (by positivity)

end Dyson.Truncate
