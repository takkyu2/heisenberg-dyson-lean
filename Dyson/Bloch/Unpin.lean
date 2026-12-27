module
public import Dyson.Bloch.TraceReturn
public import Dyson.Core.Dilute.Positive

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Ports Exposure HalfPlane Sweeps Sweeps.Circuit Dilute Filter
attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

variable {i N U k r n m T : ℕ} {s p z δ : ℝ} {a : Circuit L}

theorem assess_sub (a : Circuit L) (z : ℝ) (P : Finset (Site L))
    (f g : a.Ω → Finset (Site L) → ℝ) :
    assess a.trial z P (fun r B => f r B - g r B) =
      assess a.trial z P f - assess a.trial z P g := by
  simp only [assess,Ports.count,roll,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem pin_compare (a : Circuit L) (hz : z ∈ Set.Icc (0:ℝ) 1) (x : Site L)
    {f g : a.Ω → Finset (Site L) → ℝ}
    (hh : ∀ y b, Candidate (a.trial.wire y) {x} (covered (extra b {x})) →
      Candidate (a.trial.wire y) ∅ (covered b) →
      Exposure.colour (extra b {x}) * f y (covered (extra b {x})) ≤
        Exposure.colour b * g y (covered b))
    (hp : 0 ≤ assess a.trial z {x} f) : 0 ≤ assess a.trial z ∅ g := by
  have hm : Ports.count a.trial z {x} f ≤ Ports.count a.trial z ∅ g := by
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (roll_mono hz fun S => ?_) (a.trial.pos y)
    have hu : extra (extra (a.trial.wire y) {x}) S = extra (extra (a.trial.wire y) S) {x} := by
      rw [extra_extra,extra_extra,union_comm]
    have ht : extra (a.trial.wire y) ∅ = a.trial.wire y := by simp [extra_form]
    simp only [hu,ht]
    apply hh
    · have he := candidate_captured (extra (extra (a.trial.wire y) S) {x}) ∅
      rw [candidate_iff,extra_form,extra_form,disjoint_union_right,disjoint_union_right] at he
      rw [candidate_iff,covered,extra_form,extra_form]
      exact ⟨he.2.2.2,he.2.1,he.2.2.1.1⟩
    · have he := candidate_captured (extra (a.trial.wire y) S) ∅
      rw [candidate_iff,extra_form,disjoint_union_right] at he
      rw [candidate_iff,covered,extra_form]
      exact ⟨he.1,he.2.1,he.2.2.1⟩
  have h1 := zero_lt_one.trans_le (count_one a.trial {x} hz)
  rw [assess,le_div_iff₀ h1,zero_mul] at hp
  exact div_nonneg (hp.trans hm) (zero_le_one.trans (count_one _ _ hz))

theorem unpin (a : Circuit L) (hz : z ∈ Set.Icc (0:ℝ) 1) (x : Site L)
    {f d : a.Ω → Finset (Site L) → ℝ} {c e b : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (hf : ∀ y B, Candidate (a.trial.wire y) ∅ B → 0 ≤ f y B)
    (hd : ∀ y B, Candidate (a.trial.wire y) {x} B → 0 ≤ d y B ∧ f y B ≤ c + d y B)
    (h1 : a.trial.fully z {x} ≤ 2*assess a.trial z {x} f)
    (h2 : assess a.trial z {x} d ≤ e) (h3 : a.trial.fully z {x} ≤ b) :
    a.trial.fully z {x} ≤ 2 * assess a.trial z ∅ f + (2*c+b)*b + 2*e := by
  let q := a.trial.fully z {x}/2
  have hq : 0 ≤ q := div_nonneg (a.trial.fully_mem hz _).1 (by norm_num)
  let hit := fun B : Finset (Site L) => if ({x} : Finset (Site L)) ⊆ B then (1:ℝ) else 0
  have ht : 0 ≤ assess a.trial z {x} (fun y B => f y B - d y B - (q-e)) := by
    rw [assess_sub,assess_sub,assess_const _ _ hz]
    unfold q; linarith
  have hh : 0 ≤ assess a.trial z ∅ (fun y B => f y B + (c+q)*hit B - (q-e)) := by
    refine pin_compare a hz x ?_ ht
    intro y b hB hC
    have hp := (factor_pos b.2 b.1).le
    have hp' : 0 ≤ Exposure.colour (extra b {x}) := (factor_pos _ _).le
    by_cases hx : x ∈ covered b
    · rw [show hit (covered b) = 1 by simp [hit,hx],mul_one]
      have ha := mul_le_mul_of_nonneg_left (show f y (covered (extra b {x})) -
          d y (covered (extra b {x})) - (q-e) ≤ c+e by linarith [(hd y _ hB).2]) hp'
      refine ha.trans ((mul_le_mul_of_nonneg_right (extra_le b {x}) (add_nonneg hc he)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [hf y _ hC]) hp
    · obtain ⟨h4,h5⟩ := unchanged b (T := {x}) (by simp [hx])
      have h6 := (hd y _ hB).1
      rw [h4] at h6
      rw [h4,h5,show hit (covered b) = 0 by simp [hit,hx]]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
  rw [assess_sub,assess_add,assess_scale,assess_const _ _ hz,assess_statistic] at hh
  have h4 : a.trial.statistic z hit = a.trial.fully z {x} := (a.trial.fully_eq z _).symm
  rw [h4] at hh
  have hb := (a.trial.fully_mem hz {x}).1
  have h5 := mul_le_mul (add_le_add_right h3 (2*c)) h3 hb (by linarith)
  unfold q at hh
  linarith

end Dyson.Bloch
