module
public import Dyson.Truncate.Bound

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

def safe (μ : Mesh L) (s : ℝ) (x : Site L) (r : Story L) :=
  Grouped μ {x} r (Growth.factor s)

def topCost (s : ℝ) := (1+s)*Growth.factor s*ceiling (Census.basic s)^2

theorem cap_nn (hs : 0 ≤ s) : 0 ≤ topCost s := by
  have := factor_nn s;unfold topCost;positivity

theorem cap_order : Size 1 topCost := by
  have hc : Size 0 (fun s => ceiling (Census.basic s)) :=
    (Size.const _).sum ((Size.const _).prod basic_size)
  apply Size.weaken ((((Size.const 1).add Size.id).mul factor_size).mul (hc.power 2))
  norm_num

theorem good (hs : Scope s) (hm : Slow μ) (hw : Wide μ r)
    (he : μ.d*hits r ≤ 1) (hl : Light μ x r (gauge s))
    (hp : Envelope μ x r (3*gauge s)) : safe μ s x r := by
  have hg := hs.high
  have hq := hs.quota
  apply Calm.group hm hw (by simp;linarith) (by linarith) he
  · intro i hi j hj hn;simp at hi hj;exact (hn (hi.trans hj.symm)).elim
  · intro y hy a u b hu;rw [mem_singleton] at hy;subst y
    exact (hl a u b hu).trans (mul_le_mul_of_nonneg_right (by linarith)
      (by have := duration_nn μ u;positivity))
  intro y hy a u b hu;rw [mem_singleton] at hy;subst y
  exact (hp a u b hu).trans (mul_le_mul_of_nonneg_right hq (sqrt_nonneg _))

theorem on_safe (hs : Scope s) (ht : duration μ r ≤ s) (h : safe μ s x r) :
    budget μ (signal μ) {x} r ≤ topCost s := by
  have ht' := (add_le_add (le_refl (1:ℝ)) ht).trans hs.time
  apply (actual h ht').trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm (1+s)]
  exact h.reg.sum.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ht) h.nn)

end Dyson.Truncate
