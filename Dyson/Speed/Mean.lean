module
public import Dyson.Speed.Panel

@[expose] public section
noncomputable section
namespace Dyson.Speed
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

theorem atom_bound (hm : Slow μ) (x : Site L) {W : Tick L → ℝ}
    (hp : ∀ c, 0 ≤ W c) (hh : ∀ a, W (some a) ≤ 4*W none) :
    μ.atom (fun c => strike c x * W c) ≤ 48*μ.d* μ.atom W := by
  have ht : 1/2*W none ≤ μ.atom W := by
    change _ ≤ μ.pull W
    rw [Mesh.pull]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by unfold Slow at hm;linarith) (hp _))
      (mul_nonneg μ.nn (sum_nonneg fun _ _ => hp _))
  rw [μ.expand (fun c => strike c x * W c)]
  simp only [strike_none,zero_mul,sub_zero,zero_add,strike_some]
  have he := sum_le_sum (s:=univ) fun a _ => mul_le_mul_of_nonneg_left (hh a) (ends_nn a x)
  rw [← Finset.sum_mul,sum_ends] at he
  linarith only [mul_le_mul_of_nonneg_left he μ.nn,mul_le_mul_of_nonneg_left ht μ.nn]

theorem average_advance (ν : Avg (Story L)) (μ : Mesh L) (c : Tick L)
    (Z : Finset (Site L)) (x : Site L)
    (hp : ∀ i, ν (fun r => F r * boost μ Z r i) ≤ C) :
    ν (fun r => F r * advance μ c (boost μ Z r) x) ≤
    (1 + 54*μ.d + 9*strike c x)*C := by
  have hv : ν (fun r => F r * flow (boost μ Z r) x) ≤ 6*C := by
    simp only [flow,Finset.mul_sum,mul_left_comm (F _) (ends _ _),Avg.sum,Avg.scale]
    apply le_trans (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
      (hp (swap (some a) x)) (ends_nn a x)))
    rw [← Finset.sum_mul,sum_ends]
  simp only [advance,mul_add,mul_left_comm (F _) (9*_ : ℝ),Avg.add,Avg.scale]
  linarith only [hp x,mul_le_mul_of_nonneg_left hv μ.nn,
    mul_le_mul_of_nonneg_left (hp (swap c x)) (strike_nn c x)]

theorem average_step (hm : Slow μ) {W : Tick L → ℝ}
    (hp : ∀ c, 0 ≤ W c) (hh : ∀ a, W (some a) ≤ 4*W none)
    (x : Site L) (hd : 0 ≤ t) :
    μ.atom (fun c => (1+54*μ.d+9*strike c x)*(t*W c)) ≤
    (1+486*μ.d)*t*μ.atom W := by
  simp only [add_mul,mul_assoc,Avg.add,Avg.scale,mul_left_comm (strike _ _) t]
  linarith only [mul_le_mul_of_nonneg_left (atom_bound hm x hp hh) hd]

theorem crude (hm : Slow μ) (hh : 0 ≤ h) (n : ℕ) (τ : Equiv.Perm (Site L))
    (Z : Finset (Site L)) (x : Site L) :
    μ.run n (fun r => light h τ r * boost μ Z r x) ≤
    (1+486*μ.d)^n * μ.run n (light h τ) := by
  induction n generalizing τ x with
  | zero => simp [boost]
  | succ n ih =>
    let W (c : Tick L) := μ.run n (fun r => light h τ (c::r))
    have hp (c : Tick L) : 0 ≤ W c := Avg.ge _ fun _ => light_ge ..
    have hh' (a : Edge L) : W (some a) ≤ 4*W none := by
      unfold W;rw [← Avg.scale];exact Avg.mono _ (ratio hh τ a)
    rw [Mesh.front,Mesh.front,pow_succ']
    apply le_trans _ (average_step hm hp hh' x (by have := μ.hd;positivity))
    apply Avg.mono;intro c
    apply le_trans _ (average_advance (F:=fun r => light h τ (c::r)) (μ.run n) μ c Z x
      (by intro i;simpa only [W,light_front] using ih (swap c * τ) i))
    apply Avg.mono;intro r
    apply mul_le_mul_of_nonneg_left _ (light_ge ..)
    rw [boost];split
    · exact le_rfl
    exact (boost_ge μ Z r x).trans (advance_ge μ c (boost_nn μ Z r) x)

theorem expected (hm : Slow μ) (hh : 0 ≤ h) (n : ℕ) (Z : Finset (Site L)) (x : Site L) :
    paintLaw μ n h (fun r => boost μ Z r x) ≤ exp (486*(n*μ.d)) := by
  change μ.run n (fun r => Screen.density h r * boost μ Z r x) / total μ n h ≤ _
  rw [div_le_iff₀ (total_pos ..)]
  have he : light h (1 : Equiv.Perm (Site L)) = Screen.density h := by
    funext r;simp [light,Screen.density]
  have ht := crude hm hh n 1 Z x
  rw [he] at ht
  apply ht.trans;apply mul_le_mul_of_nonneg_right _ (total_pos ..).le
  have := μ.hd
  rw [show 486*(n*μ.d) = n*(486*μ.d) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (486*μ.d)]) n

end Dyson.Speed
