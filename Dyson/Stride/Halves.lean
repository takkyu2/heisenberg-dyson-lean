module
public import Dyson.Stride.Works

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

def upper (g : Grid L s) (a : Play L) := a.1.take g.n
def lower (g : Grid L s) (a : Play L) := a.1.drop g.n
def midpoint (g : Grid L s) (a : Play L) := travel a.2 (upper g a)

theorem onGrid.length (ha : onGrid g₀ a₀) : (upper g₀ a₀).length = g₀.n ∧
    (lower g₀ a₀).length = g₀.n := by simp [upper,lower,ha.1]

theorem onGrid.round (ha : onGrid g₀ a₀) :
    travel (midpoint g₀ a₀) (lower g₀ a₀) = a₀.2 := by
  rw [midpoint,upper,lower,← travel_join,List.take_append_drop,ha.2]

def entry (g : Grid L s) (n : ℕ) : Scheme L := fun a _ =>
  course g.p (midpoint g a) ((lower g a).take n)

def extra (g : Grid L s) : Scheme L := fun a x =>
  course g.p (insert x a.2) (upper g a)

structure Regular (g : Grid L s) (hh : 0 ≤ h) (ρ K : ℝ) : Prop where
  slow : Slow g.p
  fee : load g.p (g.n+g.n) hh ≤ ρ
  pos : 0 ≤ ρ
  threshold : 0 ≤ K

theorem Regular.entry_piece (H : Regular g₀ hh ρ K) (hn : n ≤ g₀.n) (C : ℝ) :
    Works g₀ hh C K ρ n 0 (entry g₀ n) := by
  refine ⟨fun a => tab g₀.p 0 K (midpoint g₀ a) 0 ((Rotation.spin g₀.n a).1.take n),?_,?_⟩
  · intro a ha
    have hu := normal g₀.p C K (midpoint g₀ a) 0 ((lower g₀ a).take n)
    rw [List.length_take,ha.length.2,min_eq_left hn] at hu
    have hs : (Rotation.spin g₀.n a).1.take n = (lower g₀ a).take n :=
      List.take_append_of_le_length (by change n ≤ (lower g₀ a).length;rw [ha.length.2];exact hn)
    simp only [hs];exact hu
  intro m
  have he := Rotation.exchange g₀.p g₀.n g₀.n hh
    (fun a => tab g₀.p 0 K a.2 0 (a.1.take n) m)
  exact he.le.trans (tab_mean g₀ H.slow H.threshold H.pos le_rfl H.fee (by omega) m)

theorem Regular.extra_piece (H : Regular g₀ hh ρ K) (hC : 0 ≤ C) (hp : C ≤ ρ)
    (hk : C*K ≤ 1) :
    Works g₀ hh C K ρ g₀.n (stretch g₀.p C K g₀.n) (extra g₀) := by
  refine ⟨fun a => tab g₀.p C K a.2 0 (upper g₀ a),?_,fun m =>
    tab_mean g₀ H.slow H.threshold hp hC H.fee (by omega) m⟩
  intro a ha
  have hu := mark g₀.p hC hk a.2 1 (b₂:=0) (fun _ => ⟨le_rfl,H.threshold⟩) (upper g₀ a)
  rw [ha.length.1] at hu
  exact hu

end Dyson.Stride
