module
public import Dyson.Energy.Mirror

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

def leg (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (a : Edge L) :=
  sideCost μ B r a.1 (Shell.axis a) + sideCost μ B r (tip a) (-Shell.axis a)

def stroke (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :=
  ∑ i, sideCost μ B r i (increment c i)

def stride (B : Finset (Site L)) (c : Tick L) (i : Site L) :=
  if i ∈ B then 0 else increment c i

theorem blank (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    sideCost μ B r i 0 = 0 := by simp [sideCost]

@[simp] theorem stroke_nil (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    stroke μ B r none = 0 := by
  have ht (i : Site L) : increment none i = 0 := by simp [increment,axial,inc_none]
  simp [stroke,ht,blank]

theorem stroke_some (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (a : Edge L) :
    stroke μ B r (some a) = leg μ B r a := by
  have he (i : Site L) : sideCost μ B r i (increment (some a) i) =
      (if i=a.1 then sideCost μ B r i (Shell.axis a) else 0) +
      (if i=tip a then sideCost μ B r i (-Shell.axis a) else 0) := by
    have hp := endpoints μ.wide a
    by_cases hi : i = a.1
    · subst i;simp [increment,inc,hp,Shell.axis]
    by_cases ht : i = tip a
    · subst i;simp [increment,inc,hi,Shell.axis,axial]
    simp [increment,inc,hi,ht,axial,blank]
  simp only [stroke,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,leg]

theorem stroke_move (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    stroke μ B r c = ∑ i, (stride B c i ^2 - 2*wind μ B r i * stride B c i) := by
  apply sum_congr rfl;intro i _
  unfold sideCost stride;split <;> ring

theorem paid (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    ∑ a, leg μ B r a = 2*(Gas.vol L-B.card) := by
  simp_rw [← stroke_some,stroke];rw [sum_comm]
  have he (i : Site L) :
      ∑ a : Edge L, sideCost μ B r i (increment (some a) i) =
      2-(if i ∈ B then 2 else 0) := by
    unfold increment
    rw [sum_inc μ.wide i (fun v => sideCost μ B r i (axial v)) (by simpa [axial] using blank μ B r i),
      Cubic.sum_dirs]
    by_cases hi : i ∈ B
    · simp [sideCost,hi]
    norm_num [sideCost,hi,axial,e₁,e₂,e₃]
  simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_mem,
    univ_inter,Gas.vol];ring

end Dyson.Energy
