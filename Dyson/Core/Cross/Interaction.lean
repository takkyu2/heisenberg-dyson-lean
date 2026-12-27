module
public import Dyson.Core.Cross.Shift
public import Dyson.Core.Cross.Overlap

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}
open scoped Kronecker
variable {T : Two}

variable {ι : Type} [Fintype ι]

def interaction (p : ι → Noise) : Family := (2:ℝ) • ∑ i, overlap (p i)

theorem interaction_h (p : ι → Noise) (n : Size) : (interaction p n).IsHermitian := by
  simp only [interaction,Pi.smul_apply,Finset.sum_apply]
  exact (hermitian_sum _ (fun i => overlap_h (p i) n)).smul (IsSelfAdjoint.all _)

theorem quiet (hs : 0 ≤ s) (hc : Uniform s) (p : ι → Noise) : Quiet s (interaction p) :=
  (Quiet.sum _ _ (fun i _ => quiet_overlap hs hc (p i))).scale _

theorem product (p : ι → Noise) (n : Size) (s h : ℝ) {G : Op (Site n.val)} (hg : State G) :
    avg (hot n.val s h ⊗ₖ G) (interaction p n) = 0 := by
  simp only [interaction,overlap,Pi.smul_apply,Finset.sum_apply,map_sum,map_smul,smul_eq_mul]
  have hx := hot_state n.val s h
  simp only [avg_kron hx.1 hg.1 (field_h (proper _) _ _) (field_h (proper _) _ _),balanced,
    zero_mul,sum_const_zero,mul_zero]

theorem half_loss (hs : 0 ≤ s) (hc : Uniform s) (p : ι → Noise) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ A : Doubled (side n), A.IsHermitian →
      t * avg (exp A) (interaction p (even n)) ≤ t * ε*(side n:ℝ)^3 + loss s A / 2 := by
  obtain ⟨c,hc,he⟩ := quiet hs hc p ε hε
  have ht : Tendsto (fun t : ℝ => t*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t*c) (𝓝 0) (𝓝 (0*c)) from tendsto_id.mul_const c))
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const
    (show (0:ℝ)<1/2 by norm_num)] with t (hp : 0 < t) htc
  filter_upwards [he] with n hn
  intro A ha
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hn A ha)) hp.le).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right htc (loss_pos ha s)]

end Dyson.Core.Cross
