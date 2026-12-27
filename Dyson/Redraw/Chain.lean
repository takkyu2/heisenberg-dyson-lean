module
public import Dyson.Redraw.Iterate

@[expose] public section
noncomputable section
namespace Dyson.Redraw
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

def billAt (μ : Mesh L) (n : ℕ) (C : ℝ) := (n:ℝ)*(units L*μ.d^2*C*factorAt μ n)

theorem chain (μ : Mesh L) (n : ℕ) (B : Finset (Site L))
    (hc : 0 ≤ C) (hf : ∀ r, |F r| ≤ C * exp (2*hits r)) :
    |resample μ n B F-μ.run n F| ≤ billAt μ n C := by
  induction n generalizing B F C with
  | zero => simp [resample,Screen.update,billAt]
  | succ n ih =>
    let H (c : Tick L) := μ.run n (fun r => F (c::r))
    have hv (c : Tick L) : |H c| ≤ C*exp 2*factorAt μ (n+1) := by
      apply (Avg.abs_le ..).trans
      apply ((μ.run n).mono (fun r => hf (c::r))).trans
      simp only [Screen.hits,mul_add,exp_add,Avg.scale]
      rw [mul_assoc (C:ℝ) (exp 2)]
      apply mul_le_mul_of_nonneg_left _ hc
      have ht : Screen.bill c ≤ 1 := by cases c <;> norm_num [Screen.bill]
      exact mul_le_mul (exp_le_exp.mpr (by linarith only [ht])) ((run_exp ..).trans (cost_le μ n))
        (Avg.ge _ fun _ => (exp_pos _).le) (exp_pos _).le
    rw [advance,Mesh.front]
    apply (abs_sub_le _ (μ.atom (fun c => μ.atom (fun e => H (repl B c e)))) _).trans
    apply le_trans (b:=(n:ℝ)*(units L*μ.d^2*C*factorAt μ (n+1))+
      2*Energy.width L^2*μ.d^2*(C*exp 2*factorAt μ (n+1)))
    · apply add_le_add _ (one_step μ B hv)
      have h1 (c e : Tick L) : |resample μ n (send B c) (fun r => F (repl B c e::r))-
          H (repl B c e)| ≤ n*(units L*μ.d^2*C*factorAt μ n)*exp (2*Screen.bill (repl B c e)) := by
        apply (ih (send B c) (F:=fun r => F (repl B c e::r))
          (C:=C*exp (2*Screen.bill (repl B c e))) (by positivity) ?_).trans_eq
        · unfold billAt;ring
        intro r;simpa only [Screen.hits,mul_add,exp_add,mul_assoc] using hf (repl B c e::r)
      apply (Avg.difference ..).trans
      apply (μ.atom.mono (fun c => (Avg.difference ..).trans (μ.atom.mono (h1 c)))).trans
      simp only [Avg.scale]
      have := units_nn L;have := bill_nn μ n
      apply (mul_le_mul_of_nonneg_left (toll μ B)
        (by positivity : 0 ≤ n*(units L*μ.d^2*C*factorAt μ n))).trans_eq
      rw [mul_assoc,mul_assoc,increase]
    unfold billAt units;push_cast;exact le_of_eq (by ring)

end Dyson.Redraw
