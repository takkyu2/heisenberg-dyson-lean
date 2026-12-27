module
public import Dyson.Channel.Far
public import Dyson.Influx.Sum

@[expose] public section
noncomputable section
namespace Dyson.Calm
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

def pay (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) (x : Site L) (c : Tick L) :=
  ρ*α (inc c x) - 6*ρ^2*μ.d

theorem centered (μ : Mesh L) (x : Site L) (α : Cubic.Site →+ ℝ) :
    μ.atom (fun c => α (inc c x)) = 0 := by
  rw [μ.jump x α,Cubic.sum_dirs];simp

theorem count_strike (μ : Mesh L) (x : Site L) :
    μ.atom (fun c => strike c x) = 6*μ.d := by
  rw [Mesh.expand]
  simp only [strike_none,strike_some,sub_zero,sum_ends,zero_add,mul_comm]

theorem point_bound (h : UnitForm α) (hl : 3 ≤ L) (hr : |ρ| ≤ 1) (c : Tick L) (x : Site L) :
    |ρ*α (inc c x)| ≤ 1 ∧ |ρ*α (inc c x)| ≤ strike c x := by
  have he : |ρ*α (inc c x)| ≤ 1 := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (h.steps hl ..)
  refine ⟨he,?_⟩
  rcases Channel.idle_if c x with hz|hz
  · rw [hz,map_zero,mul_zero,abs_zero];exact Cuts.strike_nn ..
  exact he.trans hz

theorem mgf (μ : Mesh L) (x : Site L) (h : UnitForm α) (hr : |ρ| ≤ 1) :
    μ.atom (fun c => exp (pay μ α ρ x c)) ≤ 1 := by
  have hh (c : Tick L) :
      exp (ρ*α (inc c x)) ≤ 1+ρ*α (inc c x)+ρ^2*strike c x := by
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (point_bound h μ.wide hr c x).1)).2
    have ht : (α (inc c x))^2 ≤ strike c x := by
      rcases Channel.idle_if c x with hz|hz
      · simpa only [hz,map_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
          Cuts.strike_nn c x
      have ha := pow_le_pow_left₀ (abs_nonneg _) (h.steps μ.wide c x) 2
      rw [sq_abs,one_pow] at ha;exact ha.trans hz
    rw [mul_pow] at he
    linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg ρ)]
  have hh' := μ.atom.mono hh
  rw [Avg.add,Avg.add,Avg.const,Avg.scale,Avg.scale,count_strike,centered] at hh'
  simp only [pay,exp_sub,Avg.div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  linarith only [hh',add_one_le_exp (6*ρ^2*μ.d)]

theorem fluct (μ : Mesh L) (x : Site L) (h : UnitForm α) (hr : |ρ| ≤ 1) (c : Tick L) :
    1-exp (pay μ α ρ x c) ≤ strike c x + 6*μ.d ∧
    exp (pay μ α ρ x c)-1 ≤ 2*strike c x := by
  have ht := point_bound h μ.wide hr c x
  have hd := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs,one_pow] at hd
  unfold pay
  constructor
  · linarith only [add_one_le_exp (ρ*α (inc c x) - 6*ρ^2*μ.d),
      mul_le_mul_of_nonneg_right hd μ.nn,(abs_le.mp ht.2).1]
  have he := exp_le_exp.mpr (sub_le_self (ρ*α (inc c x))
    (show 0 ≤ 6*ρ^2*μ.d by have := μ.hd;positivity))
  linarith only [he,(abs_le.mp (abs_exp_sub_one_le ht.1)).2,ht.2]

def top (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) : Site L → Story L → ℝ
  | _,[] => 1
  | x,c::r => max 1 (exp (pay μ α ρ x c)*top μ α ρ (swap c x) r)

def scan (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) : Site L → Story L → ℝ
  | _,[] => 1
  | x,c::r => max (scan μ α ρ (swap c x) r) (top μ α ρ x (c::r))

theorem top_ge (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) (x : Site L) (r : Story L) :
    1 ≤ top μ α ρ x r := by cases r;exact le_rfl;apply le_max_left

theorem scan_ge (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) (x : Site L) (r : Story L) :
    top μ α ρ x r ≤ scan μ α ρ x r := by cases r;exact le_rfl;apply le_max_right

end Dyson.Calm
