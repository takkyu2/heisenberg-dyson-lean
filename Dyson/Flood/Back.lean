module
public import Dyson.Flood.Complete

@[expose] public section
noncomputable section
namespace Dyson.Flood
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}

theorem on_marks (μ : Mesh L) (B : SetL L) (r : Story L) (hi : i ∈ B) (j : Site L) :
    course μ B r i j = Ledger.one (dest r i = j) := by
  rw [course,Matrix.of_apply,← (μ.run r.length).const (Ledger.one (dest r i = j))]
  apply same;intro w hw
  have he := (recorded (Screen.update B r w) hi).symm
  rw [record_update B hw.symm,recorded _ hi] at he
  rw [he]

theorem back_gate (μ : Mesh L) (B : SetL L) (c : Tick L) :
    gate μ (send B c) c = (gate μ B c)ᵀ := by
  have he (a : Tick L) : repl (send B c) c a = repl B c a := by
    cases c with
    | none => simp
    | some e =>
      by_cases hf : Free B e
      · rw [hf.send_eq]
      have hm : ¬ Free (send B (some e)) e := by
        intro h
        apply hf
        constructor
        · intro hi
          have hj := mem_send (c:=some e) |>.mpr hi
          apply h.2;simpa [Gas.swap] using hj
        intro hi
        have hj := mem_send (c:=some e) |>.mpr hi
        apply h.1;simpa [Gas.swap] using hj
      simp [repl,seen,hf,hm]
  ext i j;rw [Matrix.transpose_apply,gate_symm μ B c]
  simp only [gate,Matrix.of_apply,he]

theorem backwards (μ : Mesh L) (B : SetL L) (r : Story L) :
    course μ (travel B r) r.reverse = (course μ B r)ᵀ := by
  induction r generalizing B with
  | nil => simp
  | cons c r ih =>
    rw [travel_front,List.reverse_cons,join,travel_back,front,ih,front,empty,mul_one,
      Matrix.transpose_mul,back_gate]

theorem exits {j : Site L} (μ : Mesh L) (r : Story L) (h : i ∉ B) (hj : j ∈ travel B r) :
    course μ B r i j = 0 := by
  rw [← Matrix.transpose_apply (course μ B r) j i,← backwards,on_marks _ _ _ hj]
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have hn : k ≠ i := by rintro rfl;contradiction
  simp [dest_reverse,Ledger.one,hn]

end Dyson.Flood
