module
public import Dyson.Stride.Halves

@[expose] public section
noncomputable section
namespace Dyson.Stride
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
open Dyson.Flood
open Dyson.Reservoir
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

variable {g₀ : Grid L s} {a₀ : Play L}

def trail (g : Grid L s) : Bool → ℕ → Scheme L
  | _, 0 => fun _ _ => 1
  | t, n+1 => fun a x => (if t then extra g a x else entry g g.n a x) * trail g (!t) n a x

theorem trail_add (g : Grid L s) (t : Bool) (n m : ℕ) :
    ∃ y, trail g t (n+m) = fun a x => trail g t n a x * trail g y m a x := by
  induction n generalizing t with
  | zero => exact ⟨t,by ext a x : 2;simp [trail]⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (!t)
    exact ⟨y,by rw [Nat.succ_add];simp only [trail,hy,Matrix.mul_assoc]⟩

theorem trail_sub (g : Grid L s) (t : Bool) (n : ℕ) (a : Play L) (x : Site L) :
    Submarkov (trail g t n a x) := by
  induction n generalizing t with
  | zero => rw [trail];exact Submarkov.one
  | succ n ih =>
    rw [trail];apply Submarkov.mul _ (ih _)
    split <;> exact course_sub ..

theorem Regular.pieces (H : Regular g₀ hh ρ K) (hC : 0 ≤ C) (hp : C ≤ ρ)
    (hk : C*K ≤ 1) (t : Bool) (j : ℕ) :
    ∃ w ≤ j*stretch g₀.p C K g₀.n,
      Works g₀ hh C K ρ (j*g₀.n) w (trail g₀ t j) := by
  have hs : 0 ≤ stretch g₀.p C K g₀.n := by
    have ht := H.threshold
    have hd := g₀.p.hd
    unfold stretch rateCap;positivity
  induction j generalizing t with
  | zero =>
    refine ⟨0,by simp,fun _ _ => 0,?_,?_⟩
    · intro a _;rw [Nat.zero_mul,trail];exact zero _ _ _
    intro m;simp [sumFuel]
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih (!t)
    rw [Nat.succ_mul,Nat.add_comm _ g₀.n,Nat.cast_succ]
    cases t
    · exact ⟨0+w,by linarith,(H.entry_piece le_rfl C).mul he⟩
    exact ⟨stretch g₀.p C K g₀.n+w,by linarith,(H.extra_piece hC hp hk).mul he⟩

end Dyson.Stride
