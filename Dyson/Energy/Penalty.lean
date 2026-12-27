module
public import Dyson.Energy.Toll

@[expose] public section
noncomputable section
namespace Dyson.Energy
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

def expense (μ : Mesh L) (f : Edge L → ℝ) (c : Tick L) :=
  strokeAt f c ^ 2 + μ.d * ∑ e, f e ^2

def budget (μ : Mesh L) (A : Rewards L) (B : Finset (Site L)) (r : Story L) :=
  cuts r (fun u c _ => expense μ (A (travel B u) u.reverse) c)

theorem budget_end (μ : Mesh L) (A : Rewards L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    budget μ A B (r++[c]) = budget μ A B r + expense μ (A (travel B r) r.reverse) c := by
  rw [budget,Cuts.join];simp [cuts,budget]

theorem budget_nn (μ : Mesh L) (A : Rewards L) (B : Finset (Site L)) (r : Story L) :
    0 ≤ budget μ A B r :=
  Cuts.nonneg fun _ _ _ _ => add_nonneg (sq_nonneg _) (mul_nonneg μ.nn
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem damp (x : ℝ) : exp (x-x^2) ≤ 1+x+x^2 := by
  by_cases h : |x| ≤ 1
  · apply (exp_le_exp.mpr (sub_le_self x (sq_nonneg x))).trans
    linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le h)).2]
  have hm : 1 ≤ x^2 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one (not_le.mp h).le 2
  have hz : x ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  exact (exp_le_one_iff.mpr (sub_nonpos.mpr hz)).trans (by nlinarith [sq_nonneg (x+1)])

theorem expected (μ : Mesh L) (f : Edge L → ℝ) :
    μ.atom (strokeAt f) = μ.d * ∑ a, f a := by
  rw [Mesh.expand];simp [strokeAt]

theorem insure (μ : Mesh L) (f : Edge L → ℝ) (t : ℝ) :
    μ.atom (fun c => exp (t*net μ f c-t^2*expense μ f c)) ≤ 1 := by
  let M := t*(μ.d*∑ a, f a) + t^2*(μ.d*∑ a, f a^2)
  have he (c) : t*net μ f c-t^2*expense μ f c =
      t*strokeAt f c-(t*strokeAt f c)^2-M := by unfold M net expense;ring
  simp only [he,exp_sub _ M,Avg.div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  apply (μ.atom.mono (fun c => damp (t*strokeAt f c))).trans
  have hh (c) : strokeAt f c ^ 2 = strokeAt (fun a => f a^2) c := by
    cases c <;> simp [strokeAt]
  simp only [mul_pow,hh,Avg.add,Avg.const,Avg.scale,expected]
  exact (show _ = M+1 by unfold M;ring).trans_le (add_one_le_exp _)

theorem martingale (μ : Mesh L) (A : Rewards L) (B : Finset (Site L)) (t : ℝ) (n : ℕ) :
    μ.run n (fun r => exp (t*driftNet μ A B r-t^2*budget μ A B r)) ≤ 1 := by
  induction n with
  | zero => simp [driftNet,budget]
  | succ n ih =>
    rw [Mesh.back]
    apply le_trans _ ih
    apply Avg.mono;intro r
    simp only [drift_end,budget_end,mul_add,add_sub_add_comm,exp_add,Avg.scale]
    exact mul_le_of_le_one_right (exp_pos _).le (insure μ _ t)

end Dyson.Energy
