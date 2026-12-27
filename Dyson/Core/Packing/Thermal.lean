module
public import Dyson.Core.Packing.Window

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}

open Filter Topology Boxes

def Tight (s η : ℝ) (R : ℕ) [NeZero R] : Prop :=
  ∀ (L : ℕ) [NeZero L], R^2 ≤ L → ∀ h : ℝ, 0 ≤ h → h*R ≤ 1 →
    avg (exp (torusOp L s h)) (∑ x : Site L, blockC R x) ≤ (L:ℝ)^3 * ((m s)^2 + η)

theorem criterion (hs : 0 ≤ s) (ha : 0 < a) (hl :
    logZ (torusOp R s 0 + penalty R a) - logZ (torusOp R s 0) +
        2*((27*s+4)*(R:ℝ)^2) ≤ a*(R:ℝ)^3*((m s)^2+η)) : Tight s η R := by
  intro L _ hL h hh hh'
  have hu : R ≤ L := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) R).trans hL
  let G := exp (torusOp L s h)
  let k := (Fintype.card (Labels L R):ℝ)
  have hk : 0 < k := by
    unfold k; rw [labels_card]; exact_mod_cast pow_pos (Nat.div_pos hu (NeZero.pos R)) 3
  have he (x : Site L) : avg G (independent (grid hu x) (penalty R a)) ≤
      k * (a*(R:ℝ)^3*((m s)^2+η)) := by
    refine (budget _ (torusOp_hermitian L s h) (torusOp_hermitian R s 0) (penalty_h R a)
      (overhead hs hh hh' hu hL x)).trans ?_
    rw [mul_left_comm (2:ℝ),← mul_add]
    exact mul_le_mul_of_nonneg_left hl hk.le
  have he' := sum_le_sum (s := univ) fun x _ => he x
  rw [grid_average,sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow,
    mul_left_comm ((L:ℝ)^3) k,mul_left_comm ((L:ℝ)^3)] at he'
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left he' hk) (mul_pos ha (volume_pos R))

theorem tight (hs : 0 ≤ s) (hη : 0 < η) :
    ∀ᶠ n in atTop, Tight s η (side n) := by
  let ε := min 1 (η/4)
  have hp : 0 < ε := by unfold ε; positivity
  have hε : (m s+ε)^2 ≤ (m s)^2+η/2 := by
    have he : ε ≤ 1 := min_le_left _ _
    have ht : ε ≤ η/4 := min_le_right _ _
    nlinarith [(m_range hs).2]
  obtain ⟨a,ha,d,hd⟩ := casimir_bound hs hp
  filter_upwards [hd,side_limit.eventually (eventually_ge_atTop
    ((|d|+2*(27*s+4))/(a*(η/2))))] with n hn hx
  apply criterion hs ha
  have h₁ := (div_le_iff₀ (by positivity : (0:ℝ) < a*(η/2))).mp hx
  have h₂ : (1:ℝ) ≤ (side n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos (side n))
  have h₃ : d ≤ |d| *(side n:ℝ)^2 :=
    (le_abs_self d).trans (le_mul_of_one_le_right (abs_nonneg _) h₂)
  nlinarith only [hn,h₃,
    mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ a*(side n:ℝ)^3),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (side n:ℝ))]

end Dyson.Core.Packing
