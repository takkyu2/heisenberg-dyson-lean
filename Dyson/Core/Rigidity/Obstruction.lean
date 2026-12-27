module
public import Dyson.Core.Rigidity.Log

@[expose] public section
noncomputable section
namespace Dyson.Core.Rigidity
open Finset Matrix Filter Topology Metric Set InnerProductSpace
open scoped Classical

variable {z w : ℂ} {q R r u v a b t ε C D T : ℝ} {f g : ℂ → ℂ}
open Real
variable {Ω : Type} [Fintype Ω] {X : Ω → ℂ → ℂ}

def Incompatible (w : ℂ) (R ε T a : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (X : Ω → ℂ → ℂ),
    ¬Data X w R (4*(ε*T)) (8*T) (2*a+2*(ε*T)) (a-5*(ε*T))

theorem obstruction (hw : 1 ≤ ‖w‖) (hu : ‖w‖ < 2) (hb : 0 < b) :
    ∃ R, ‖w‖ < R ∧ R < 2 ∧ ∃ ε > 0, ε ≤ 1 ∧ 4*ε ≤ b ∧
    ∀ᶠ T : ℝ in atTop, log 3 ≤ ε*T ∧ ∀ a, b*T ≤ a → Incompatible w R ε T a := by
  obtain ⟨x,hx,hx'⟩ := exists_between hu
  obtain ⟨r,hr,hr'⟩ := exists_between hx'
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  obtain ⟨c,hc,he⟩ := powers hw hx hr (show (0:ℝ)<12 by norm_num) (half_pos hb)
  let ε := min 1 (min (c/10) (b/44))
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1 := min_le_left _ _
  have h₂ : ε ≤ c/10 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : ε ≤ b/44 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,by linarith,hR',ε,hε,h₁,by linarith,?_⟩
  have hm := (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop hε
  filter_upwards [eventually_gt_atTop (0:ℝ), hm.eventually (eventually_ge_atTop (log 3)),
    hm.eventually (eventually_ge_atTop (log (R/(R-r))))] with T ht hv hk
  refine ⟨hv,?_⟩
  intro a ha Ω _ _ X hd
  obtain ⟨g,hg,h₄,h₅,h₆⟩ := control_log (by linarith) hR (hx.trans hr)
    hd hv hk (by nlinarith)
  let G : ℂ → ℝ := T⁻¹ • g
  have hs (z : ℂ) : G z - G 0 = (g z - g 0)/T := by
    rw [div_eq_inv_mul,mul_sub]; rfl
  have hi : ∀ z, ‖z‖ < r → G z - G 0 ≤ 12 :=
    fun z hz => by rw [hs,div_le_iff₀ ht]; exact h₄ z hz
  have hj : ∀ z, ‖z‖ < 1/2 → G z - G 0 ≤ c := by
    intro z hz
    rw [hs,div_le_iff₀ ht]
    nlinarith [h₅ z hz]
  have hz := he G hg.const_smul hi hj w rfl
  rw [hs,div_le_iff₀ ht] at hz
  nlinarith only [ha,h₆,hz,mul_pos hb ht,mul_le_mul_of_nonneg_right h₃ ht.le]

end Dyson.Core.Rigidity
