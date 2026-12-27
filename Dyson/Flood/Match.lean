module
public import Dyson.Flood.Back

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

theorem bare (μ : Mesh L) (B : SetL L) (r : Story L) (hi : i ∉ B) (j : Site L) :
    kernel (sheet μ B r) i j = course μ B r i j := by
  rw [kernel_apply,sheet,Matrix.of_apply,course,Matrix.of_apply]
  apply same;intro w _
  change kernel (raw (roll (Screen.update B r w)) B) i j = _
  rw [raw_row,roll_perm,ite_eq_right hi,Flat.one_zero]

theorem extra (μ : Mesh L) (B : SetL L) (r : Story L) (hi : i ∉ B) (x j : Site L) :
    start μ B x r i j = course μ (insert x B) r i j := by
  rw [Entry.start,Matrix.add_apply]
  by_cases hx : i = x
  · subst i
    rw [on_marks _ _ _ (mem_insert_self _ _),Flat.one_zero]
    rw [kernel_apply,sheet,Matrix.of_apply]
    simp only [← kernel_apply,raw_row,mem_insert,true_or,↓reduceIte,ite_self,Avg.const]
    simp [patch,hi]
  rw [bare _ _ _ (by simp [hi,hx])];simp [patch,hx]

theorem misses {j : Site L} (μ : Mesh L) (r : Story L) (hi : i ∉ B) (hj : j ∈ travel B r) (x : Site L) :
    course μ (insert x B) r i j = 0 := by
  by_cases hx : i = x
  · subst i
    rw [on_marks _ _ _ (mem_insert_self _ _)]
    have hm : dest r x ≠ j := fun h => hi (mem_travel.mp (h.symm ▸ hj))
    simp [Ledger.one,hm]
  apply exits μ r (by simp [hi,hx])
  exact (travel_subset r).mpr (subset_insert _ _) hj

theorem combine {A A' U U' : M (Site L)}
    (hA : ∀ i, i ∉ B → ∀ j, A i j = A' i j)
    (h₀ : ∀ i, i ∉ B → ∀ j, j ∈ D → A' i j = 0)
    (hU : ∀ i, i ∉ D → ∀ j, U i j = U' i j)
    (i : Site L) (hi : i ∉ B) (j : Site L) : (A*U) i j = (A'*U') i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl;intro k _
  rw [hA _ hi]
  by_cases hk : k ∈ D
  · rw [h₀ i hi k hk,zero_mul,zero_mul]
  rw [hU k hk]

end Dyson.Flood
