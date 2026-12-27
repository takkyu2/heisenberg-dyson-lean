module
public import Dyson.Energy.Gain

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

def signal (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (e : Edge L) :=
  if Free B e then 0 else leg μ B r e

def strokeAt (f : Edge L → ℝ) : Tick L → ℝ
  | none => 0
  | some e => f e

def net (μ : Mesh L) (f : Edge L → ℝ) (c : Tick L) :=
  strokeAt f c - μ.d * ∑ e, f e

def idleLoss (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :=
  if seen B c = none then 0 else μ.d * ∑ e, if Free B e then leg μ B r e else 0

theorem rate_change (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    ∑ e, (Flood.rate μ B c e-μ.d)*leg μ B r e =
      net μ (signal μ B r) c-idleLoss μ B r c := by
  have he (e : Edge L) : leg μ B r e = signal μ B r e +
      (if Free B e then leg μ B r e else 0) := by unfold signal;split <;> simp
  by_cases hh : seen B c = none
  · have hz : strokeAt (signal μ B r) c = 0 := by
      cases c with
      | none => rfl
      | some e =>
        have hf : Free B e := by by_contra hf;simp [seen,hf] at hh
        simp [strokeAt,signal,hf]
    rw [net,hz,idleLoss,ite_eq_left hh,sub_zero,zero_sub,Finset.mul_sum,← sum_neg_distrib]
    apply sum_congr rfl;intro e _
    by_cases hf : Free B e <;> simp [Flood.rate,hh,signal,hf]
  have hz : ∑ e, Ledger.one (c = some e)*leg μ B r e = strokeAt (signal μ B r) c := by
    cases c with
    | none => exact (hh rfl).elim
    | some a =>
      have hf : ¬Free B a := fun h => hh (by simp [seen,h])
      have ho (e : Edge L) : Ledger.one (some a = some e)*leg μ B r e =
          if e=a then leg μ B r e else 0 := by
        by_cases h : e=a
        · simp [Ledger.one,h]
        simp [Ledger.one,h,Ne.symm h]
      simp only [ho,sum_ite_eq',mem_univ,ite_true,strokeAt,signal,ite_eq_right hf]
  simp only [Flood.rate,ite_eq_right hh,sub_mul,sum_sub_distrib,hz,← Finset.mul_sum,idleLoss,net]
  rw [sum_congr rfl (fun e (_ : e ∈ univ) => he e),sum_add_distrib]
  ring

theorem signal_pair (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (e : Edge L) :
    signal μ B r e = (if tip e ∈ B then sideCost μ B r e.1 (Shell.axis e) else 0) +
      (if e.1 ∈ B then sideCost μ B r (tip e) (-Shell.axis e) else 0) := by
  by_cases hi : e.1 ∈ B <;> by_cases hj : tip e ∈ B <;> simp [signal,Free,leg,hi,hj,sideCost]

theorem signal_single (μ : Mesh L) (r : Story L) (x : Site L) (e : Edge L) :
    signal μ {x} r e =
      (if tip e = x then sideCost μ {tip e} r e.1 (Shell.axis e) else 0) +
      (if e.1 = x then sideCost μ {e.1} r (tip e) (-Shell.axis e) else 0) := by
  rw [signal_pair];simp only [mem_singleton];split_ifs <;> simp_all

theorem signal_rest (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (e : Edge L) :
    signal μ B r e = residual μ B r e + ∑ i ∈ B, signal μ {i} r e := by
  simp only [signal_single,sum_add_distrib,sum_ite_eq]
  rw [signal_pair,Shell.residual];unfold Shell.excess
  split_ifs <;> ring

theorem net_add (μ : Mesh L) (f g : Edge L → ℝ) (c : Tick L) :
    net μ (fun e => f e+g e) c = net μ f c + net μ g c := by
  cases c <;> simp only [net,strokeAt,sum_add_distrib] <;> ring

theorem net_sum (μ : Mesh L) (B : Finset (Site L)) (F : Site L → Edge L → ℝ) (c : Tick L) :
    net μ (fun e => ∑ i ∈ B, F i e) c = ∑ i ∈ B, net μ (F i) c := by
  unfold net;rw [sum_comm,sum_sub_distrib,← Finset.mul_sum];cases c <;> simp [strokeAt]

end Dyson.Energy
