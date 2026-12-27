module
public import Dyson.Redraw.Spares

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

def resample (μ : Mesh L) (n : ℕ) (B : Finset (Site L)) (F : Story L → ℝ) :=
  μ.run n fun r => μ.run n fun w => F (Screen.update B r w)

theorem advance (μ : Mesh L) (n : ℕ) (B : Finset (Site L)) (F : Story L → ℝ) :
    resample μ (n+1) B F =
      μ.atom (fun c => μ.atom (fun e => resample μ n (send B c) (fun r => F (repl B c e::r)))) := by
  simp only [resample,Mesh.front,Screen.update]
  exact congrArg μ.atom.op (funext fun c => μ.commute n μ.atom
    (fun r e => μ.run n fun w => F (repl B c e::Screen.update (send B c) r w)))

def units (L : ℕ) [NeZero L] := 2*Energy.width L^2*exp 2
def factorAt (μ : Mesh L) (n : ℕ) := exp (2*Screen.tariff L 2*(n*μ.d))

theorem units_nn (L : ℕ) [NeZero L] : 0 ≤ units L := by unfold units;positivity
theorem bill_nn (μ : Mesh L) (n : ℕ) : 0 ≤ factorAt μ n := (exp_pos _).le

theorem increase (μ : Mesh L) (n : ℕ) :
    factorAt μ n * exp (2*Screen.tariff L 2*μ.d) = factorAt μ (n+1) := by
  unfold factorAt;rw [← exp_add];congr 1;push_cast;ring

theorem cost_le (μ : Mesh L) (n : ℕ) :
    exp (Screen.tariff L 2 * (n*μ.d)) ≤ factorAt μ (n+1) := by
  unfold factorAt
  have hh := μ.hd;have ht : 0 ≤ Screen.tariff L 2 := by unfold Screen.tariff;positivity
  rw [exp_le_exp,Nat.cast_succ]
  linarith only [mul_nonneg ht hh.le,mul_nonneg ht (mul_nonneg (Nat.cast_nonneg n) hh.le)]

theorem toll (μ : Mesh L) (B : Finset (Site L)) :
    μ.atom (fun c => μ.atom (fun e => exp (2*Screen.bill (repl B c e)))) ≤
      exp (2*Screen.tariff L 2*μ.d) := by
  have ht : μ.atom (fun c => exp (2*Screen.bill c)) ≤ exp (Screen.tariff L 2*μ.d) := by
    simpa only [Mesh.front,Mesh.run_zero,Screen.hits,add_zero,Nat.cast_one,one_mul,Nat.cast_succ,Nat.cast_zero,zero_add] using
      run_exp μ (0+1) 2
  have hh (c e : Tick L) : exp (2*Screen.bill (repl B c e)) ≤
      exp (2*Screen.bill c)*exp (2*Screen.bill e) := by
    rw [← exp_add,exp_le_exp]
    cases c <;> cases e <;> simp only [repl,spare,seen] <;> split_ifs <;> norm_num [Screen.bill]
  apply (μ.atom.mono (fun c => μ.atom.mono (hh c))).trans
  simp only [Avg.scale,Avg.mul]
  exact (mul_self_le_mul_self (μ.atom.ge (fun _ => (exp_pos _).le)) ht).trans_eq
    (by rw [← exp_add];congr 1;ring)

end Dyson.Redraw
