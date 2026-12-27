module
public import Dyson.Core.BoxFlux.Failures

@[expose] public section
noncomputable section
namespace Dyson.Core.Rough
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Flight Turns Offset
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {K X Y P U W : M α} {A : Aug α} {f : α → ℝ} {i j : α}
variable {a : Lift α} {B C : Finset α} {p s z q b : ℝ}
variable {L n k r m : ℕ} [NeZero L]
variable {T : Trial α Ω} {J : Experiment T} {V : Tilt J}

variable {t : Trial α Ω} (a₀ : Experiment t)

theorem resample_test (u : Ω → ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) (B : Finset α) :
    ∑ r, t.wt r * (part z (t.wire r) B * (u (t.view B r) * a₀.value z r B)) =
      ∑ r, t.wt r * (part z (t.wire r) B * (u (t.view B r) * gain z (raw (a₀.path r) B))) := by
  have he (r : Ω) (c : ℝ) : (t.fresh B r).average (fun X => (op B z X).det * c) =
      (op B z (t.fresh B r).kernel).det * c := by
    simp only [mul_comm _ c,(t.fresh B r).prior.scale,det_exact]
  have h₁ := transfer_part t B z (fun r _ => u r * gain z (a₀.fresh B r)) (fun r => he r _)
  have h₂ := a₀.exact B (fun r X => (Pin.coeff z (t.wire r) B * u r) * score z X) (fun _ => score_test _ _)
  have ht (r : Ω) : Pin.coeff z (t.wire (t.view B r)) B = Pin.coeff z (t.wire r) B := by
    rw [Pin.coeff,Pin.coeff,mark_seen (t.seen B r)]
  have hr (r : Ω) : score z (raw (a₀.path r) B) =
      (op B z (arrow (t.wire r))).det * gain z (raw (a₀.path r) B) := by
    rw [score_eq hz (raw_sub _ _),a₀.record,arrow_move,disc_det _ _ _ (raw_kernel _ _)]
  have hf (r : Ω) : score z (a₀.fresh B r) =
      (op B z (t.fresh B r).kernel).det * gain z (a₀.fresh B r) := by
    rw [score_eq hz,disc_det _ _ _ (a₀.transition _ _)]
    rw [a₀.transition]; exact cut_sub (t.fresh _ _).submarkov _
  simp only [ht,hr,hf] at h₂
  refine h₁.trans (Eq.trans ?_ (h₂.symm.trans ?_)) <;> refine sum_congr rfl (fun r _ => ?_)
  all_goals try unfold part
  all_goals unfold op; ring

theorem average_square (hz : z ∈ Set.Ico (0:ℝ) 1) :
    assess t z ∅ (fun r B => a₀.value z r B ^ 2) ≤
      assess t z ∅ (fun r B => gain z (raw (a₀.path r) B) ^ 2) := by
  have he : assess t z ∅ (fun r B => a₀.value z r B ^ 2) =
      assess t z ∅ (fun r B => a₀.value z r B * gain z (raw (a₀.path r) B)) := by
    rw [assess,assess,count_part,count_part t z (fun r B => a₀.value z r B * _)]
    congr 1
    refine sum_congr rfl fun B _ => ?_
    simp only [sq]
    exact resample_test a₀ (fun r => gain z (a₀.fresh B r)) hz B
  have hh := assess_mono t ∅ (Set.Ico_subset_Icc_self hz)
    (f:=fun r B => 2*(a₀.value z r B * gain z (raw (a₀.path r) B)))
    (g:=fun r B => a₀.value z r B ^2 + gain z (raw (a₀.path r) B) ^ 2)
    fun r B _ => by nlinarith [sq_nonneg (a₀.value z r B - gain z (raw (a₀.path r) B))]
  rw [assess_scale,assess_add,← he] at hh
  linarith only [hh]

theorem raw_bound (hz : z ∈ Set.Ico (0:ℝ) 1) (hq : 1 ≤ q)
    (hv : 1 ≤ (1-z)*q) (a : Lift α) (B : Finset α) :
    gain z (raw a B) ^ 2 ≤ 36*q^2*Fintype.card α* ∑ i, (d a i)^4 := by
  let X := raw a B
  let g := potential z X
  have hg : 0 ≤ norm2 g := by rw [norm2_eq];positivity
  have hh : norm2 g ≤ q*gain z X := by
    nlinarith only [mul_le_mul_of_nonneg_right hv hg,
      mul_le_mul_of_nonneg_left ((sound_raw a B).bound hz (raw_sub _ _)) (zero_le_one.trans hq)]
  have hv₀ : 0 ≤ gain z X := by
    exact (mul_nonneg (sub_nonneg.mpr hz.2.le) hg).trans ((sound_raw a B).bound hz (raw_sub _ _))
  have hm : 0 ≤ cost X (2*q) 0 ((-z) • g) := sound_raw a B _ _ _
  simp only [Arc.cost,norm2,zero_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul] at hm
  have hw : 0 ≤ work X := by rw [show X = raw a B from rfl,raw_work]; positivity
  have ha : gain z X ≤ 12*q*work X := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hq)
    have ht := mul_le_of_le_one_left hg (pow_le_one₀ hz.1 hz.2.le (n:=2))
    rw [norm2] at ht hh
    unfold gain at hh ⊢
    unfold g at *
    linarith only [hm,ht,hh,mul_le_mul_of_nonneg_right hq (mul_nonneg (zero_le_one.trans hq) hw)]
  have he : work X ≤ (∑ i, d a i^2)/2 := by
    unfold X
    rw [raw_work]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun i _ => ?_
    unfold Arc.step
    split <;> simp [sq_nonneg]
  have hb := ha.trans (mul_le_mul_of_nonneg_left he (by linarith))
  apply (pow_le_pow_left₀ hv₀ hb 2).trans
  have hi := Geometry.cs_sum univ (fun i => d a i^2)
  rw [card_univ] at hi
  simp only [← pow_mul] at hi
  convert mul_le_mul_of_nonneg_left hi (show 0 ≤ 36*q^2 by positivity) using 1 <;> ring

end Dyson.Core.Rough
