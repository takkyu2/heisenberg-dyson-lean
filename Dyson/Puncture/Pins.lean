module
public import Dyson.Puncture.Trial

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator
open Dyson.Core.Quantum Dyson.Core.FreeEnergy NormedSpace
variable {h : ℝ} {x y : Site L}

theorem rest (P : Finset (Site L)) (σ : Spin (Site L)) :
    Disjoint P (down σ) ↔ ∀ x ∈ P, σ x = true := by simp [disjoint_left,down]

theorem pin_sq (D : Finset (Site L)) : pin D * pin D = pin D := by
  ext σ τ
  rw [pin,diagonal_mul,diagonal_apply]
  split_ifs <;> simp

theorem pin_star (D : Finset (Site L)) : (pin D).IsHermitian := by
  unfold IsHermitian
  ext σ τ
  by_cases ht : σ = τ
  · subst τ; simp [pin]
  · simp [pin,ht,Ne.symm ht]

theorem pin_comm (D : Finset (Site L)) (s h : ℝ) : Commute (pin D) (action D s h) := by
  have hc : Commute (pin D) (Mz (Site L)) := by
    change _ * _ = _ * _
    ext σ τ
    by_cases ht : σ = τ
    · subst τ; simp [pin,Mz,mul_comm]
    · simp [pin,Mz,ht]
  refine (hc.smul_right (h:ℂ)).add_right ((Commute.sum_right _ _ _ ?_).smul_right (s:ℂ))
  intro e _
  change _ * _ = _ * _
  ext σ τ
  rw [pin,diagonal_mul,mul_diagonal,pair,of_apply]
  split_ifs with h1 h2 h3 <;> simp
  all_goals
    have he : Disjoint D (down (swapSpin e.1 (finish D e) τ)) ↔ Disjoint D (down τ) := by
      rw [rest,rest]
      exact forall_congr' fun x => forall_congr' fun hx => by rw [swapSpin,Function.comp_apply,fixed D e x hx]
    grind

theorem state_herm (D : Finset (Site L)) (s h : ℝ) : (state D s h).IsHermitian := by
  rw [state,IsHermitian,conjTranspose_mul,(pin_star D).eq,(action_self D s h).exp.eq]
  exact (pin_comm D s h).exp_right.eq.symm

theorem holds (D : Finset (Site L)) (s h : ℝ) :
    state D s h * pin D = state D s h := by
  rw [state,mul_assoc,← (pin_comm D s h).exp_right.eq,← mul_assoc,pin_sq]

theorem pinned_state (D : Finset (Site L)) (s h : ℝ) :
    state D s h * exp (action D s h) = state D s h * state D s h := by
  conv_rhs => rhs; rw [state]
  rw [← mul_assoc,holds]

theorem pin_pair (hx : x ∈ D) (y : Site L) :
    pin D * pair x y * pin D = pin (insert y D) := by
  ext σ τ
  rw [pin,pin,mul_diagonal,diagonal_mul,diagonal_apply,pair,of_apply]
  have hf (ht : Disjoint D (down τ)) :
      Disjoint D (down (swapSpin x y τ)) ↔ τ y = true := by
    rw [rest]
    constructor
    · intro h; simpa [swapSpin] using h x hx
    · intro hy j hj
      by_cases h : j = x
      · simp [h,swapSpin,hy]
      by_cases h' : j = y
      · simp [h',swapSpin,(rest D τ).mp ht x hx]
      simp [swapSpin,Equiv.swap_apply_of_ne_of_ne h h',(rest D τ).mp ht j hj]
  have hg (ht : Disjoint D (down τ)) (hy : τ y = true) :
      swapSpin x y τ = τ := by
    funext j
    by_cases h : j = x
    · simp [h,swapSpin,hy,(rest D τ).mp ht x hx]
    by_cases h' : j = y
    · simp [h',swapSpin,hy,(rest D τ).mp ht x hx]
    simp [swapSpin,Equiv.swap_apply_of_ne_of_ne h h']
  have hh (u : Spin (Site L)) : Disjoint (insert y D) (down u) ↔ u y = true ∧ Disjoint D (down u) :=
    by simp [down]
  have hu := hh σ
  have hv := hh τ
  split_ifs <;> first | (solve | norm_num) | grind

end Dyson.Puncture
