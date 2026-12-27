module
public import Dyson.Energy.Penalty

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

def look (m : ℕ) (a : Play L) : Play L :=
  ((Rotation.spin m a).1.reverse,(Rotation.spin m a).2)

theorem stationary (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (hm : m ≤ n) (F : Play L → ℝ) :
    team μ n hh (fun a => F (look m a)) = team μ n hh F := by
  rw [← Nat.add_sub_of_le hm]
  exact (Rotation.exchange μ m (n-m) hh (fun a => F (a.1.reverse,a.2))).trans
    (Rotation.reflect μ _ hh F)

theorem look_back (hm : m ≤ r.length) (B : Finset (Site L)) :
    (look m (r,B)).1.take m = (r.take m).reverse := by
  have he : (r.take m).reverse.length = m := by
    rw [List.length_reverse,List.length_take,min_eq_left hm]
  simp only [look,Rotation.spin,List.reverse_append]
  exact List.take_left' he

theorem split_last (hm : m < r.length) :
    ∃ c : Tick L, ∃ w, r = r.take m ++ c::w ∧
      r.take (m+1) = r.take m ++ [c] ∧ r.drop m = c::w := by
  cases he : r.drop m with
  | nil =>
    have h := congrArg List.length he
    rw [List.length_drop,List.length_nil] at h;omega
  | cons c w =>
    refine ⟨c,w,?_,?_,rfl⟩
    · rw [← he,List.take_append_drop]
    rw [List.take_add,he];rfl

theorem look_bill (_hm : m < r.length) (hd : r.drop m = c::w) (B : Finset (Site L))
    (μ : Mesh L) (e : Edge L) :
    μ.d*accent μ e (look m (r,B)).1 = Ledger.one (c = some e) := by
  simp only [accent,flag,look,Rotation.spin,List.reverse_reverse,hd,List.cons_append,List.headD_cons]
  exact mul_div_cancel₀ _ μ.hd.ne'

theorem by_edge (μ : Mesh L) (f : Edge L → ℝ) (c : Tick L) :
    expense μ f c = ∑ e, (Ledger.one (c = some e)*f e^2+μ.d*f e^2) := by
  rw [sum_add_distrib,← Finset.mul_sum,expense]
  congr 1
  cases c with
  | none => simp [strokeAt,Ledger.one]
  | some a =>
    have he (e : Edge L) : Ledger.one (some a = some e)*f e^2 =
        if e=a then f e^2 else 0 := by
      by_cases hh : e = a
      · simp [Ledger.one,hh]
      simp [Ledger.one,hh,Ne.symm hh]
    simp only [he,strokeAt,sum_ite_eq',mem_univ,ite_true]

end Dyson.Energy
