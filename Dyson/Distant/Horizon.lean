module
public import Dyson.Distant.Charge

@[expose] public section
noncomputable section
namespace Dyson.Distant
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

open Channel
variable {H : ℝ}

def loss (d H : ℝ) := 12*exp (12-H)+6*d^2

theorem loss_pos (d H : ℝ) : 0 < loss d H := by unfold loss;positivity

theorem chance (h : 0 ≤ K) (ht : 0 ≤ s) (hs : duration μ r ≤ s)
    (hr : H*(10*allowance K+√(1+s)) ≤ R) (hh : μ.d*hits r ≤ d^2) :
    ∃ ρ, Mild K ρ ∧ error μ r K ρ R ≤ loss d H := by
  let x := 10*allowance K+√(1+s)
  have hx : 1 ≤ x := by unfold x;linarith only [allowance_ge h,Real.sqrt_nonneg (1+s)]
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hu : 0 ≤ allowance K := zero_le_one.trans (allowance_ge h)
  refine ⟨1/x,⟨by positivity,(div_le_self (by norm_num) hx),?_⟩,?_⟩
  · field_simp;unfold x;linarith only [sqrt_nonneg (1+s)]
  have ha : duration μ r ≤ x^2 := by
    have hh' : √(1+s) ≤ x := le_add_of_nonneg_left (by positivity)
    apply le_trans _ (pow_le_pow_left₀ (sqrt_nonneg _) hh' 2)
    rw [Real.sq_sqrt (by positivity)];linarith
  have hb : 12*(1/x)^2*duration μ r ≤ 12 := by field_simp;linarith
  have hc : H ≤ (1/x)*R := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hp];exact hr
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub hb hc)) (by norm_num))
    (by linarith only [hh])

def Fenced (B D : Finset (Site L)) (i : Site L) (R : ℕ) :=
  D ⊆ B ∧ ∀ x ∈ B, Near i x R → x ∈ D

theorem Fenced.remote (h : Fenced B D i (2*R+1)) (hL : 3 ≤ L)
    (he : ∀ x ∈ B, stays x r R) : Remote B D i R r := by
  refine ⟨h.1,fun a b hab x hx hn => ?_⟩
  obtain ⟨y,rfl⟩ := (dest a).surjective x
  rw [mem_travel] at hx ⊢
  exact h.2 y hx ((hn.trans ((he y hx).all hL hab).symm).mono (by omega))

theorem Fenced.mono (h : Fenced B D i n) (hn : k ≤ n) : Fenced B D i k :=
  ⟨h.1,fun _ hx hx' => h.2 _ hx (hx'.mono hn)⟩

theorem controlled (g : Regular μ D r K) (hi : i ∉ B)
    (h : Remote B D i R r) (ht : 0 ≤ s) (hs : duration μ r ≤ s)
    (hr : H*(10*allowance K+√(1+s)) ≤ R) (hh : μ.d*hits r ≤ d^2)
    (hd : 0 < d) (hc : Speed.bound μ r i ≤ C) :
    |wind μ B r i-wind μ D r i| ≤ expense C d (loss d H) ∧
    ∑ j, |course μ B r i j-course μ D r i j| ≤ 2*loss d H := by
  obtain ⟨ρ,hρ,he⟩ := chance g.nn ht hs hr hh
  exact ⟨(compare g hi h hρ hd hc).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he (by positivity))),
    (row g (fun hj => hi (h.1 hj)) h hρ).trans (by linarith only [he])⟩

end Dyson.Distant
