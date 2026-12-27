module
public import Dyson.Bloch.Refine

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

def sixth := 12^6 * 2^10 * densityCoeff^6
def cloudCoeff := 1 + badCoeff*sixth
def hazard (i r : ℕ) := cloudCoeff * (r:ℝ)^3 / dyad i ^ 71

theorem sixth_pos : 0 < sixth := by unfold sixth; have := densityCoeff_pos; positivity
theorem cloudCoeff_pos : 0 < cloudCoeff :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg badCoeff_pos sixth_pos.le)
theorem hazard_pos (i r : ℕ) : 0 ≤ hazard i r := by
  unfold hazard; have := dyad_pos i; have := cloudCoeff_pos; positivity

theorem sparse_sixth (i : ℕ) : sparseRate i ^ 6 ≤ sixth / dyad i ^ 71 := by
  have hh : Geometry.allowance (overlapAt i)^6 ≤ 12^6 * 2^10 * dyad i := by
    rw [Geometry.allowance,Geometry.multiplicity,mul_pow,← pow_mul,mul_assoc,dyad,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by unfold overlapAt; omega)) (by positivity)
  rw [sparseRate,mul_pow]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
  have := dyad_pos i
  rw [common,fineRate,sixth]
  field_simp

theorem sparse_walls :
    ∀ᶠ i : ℕ in atTop, wallRate (sparseRate i) ≤ Geometry.debit := by
  have ht : Tendsto (fun i => (choices:ℝ)^4*(sixth / dyad i ^ 71)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 71 ≠ 0)).comp dyad_top) (a := sixth)).const_mul
        ((choices:ℝ)^4)
  filter_upwards [ht.eventually (gt_mem_nhds Geometry.debit_pos)] with i hi
  exact (mul_le_mul_of_nonneg_left (sparse_sixth i) (by positivity :
    (0:ℝ) ≤ (choices:ℝ)^4)).trans (le_of_lt hi)

theorem dense_bill (i : ℕ) : (1/2:ℝ)^(manyAt i) ≤ 1 / dyad i ^ 71 := by
  rw [manyAt,one_div,inv_pow,dyad,← pow_mul,mul_comm i]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(71*i))
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))

theorem hazard_bound (i : ℕ) (hr : 1 ≤ r) :
    (1/2:ℝ)^(manyAt i) + badBound (sparseRate i) r ≤ hazard i r := by
  have hh := one_le_pow₀ (n := 3) (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  have hd := dyad_pos i
  have := badCoeff_pos
  exact (add_le_add ((dense_bill i).trans (div_le_div_of_nonneg_right hh (by positivity)))
    ((bad_bill _ hr).trans (mul_le_mul_of_nonneg_left (sparse_sixth i)
      (by positivity)))).trans_eq (by rw [hazard,cloudCoeff]; ring)

theorem Room.risk (hl : Room L i z) (hm : Mesh L s i U) (hs : Bracket s i) (hc : Cold i)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : wallRate (sparseRate i) ≤ Geometry.debit)
    (hw : Window L r n) :
    Risk L (slices i U) (dt s i U) z r n (hazard i r) := by
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.le⟩
  intro d hd x
  have h : SmallTests d.trial z (Dilute.cut L (smallRate i)) (sparseRate i) := by
    intro P hP hu
    exact (small_le_full (ask d P hP) hz' _).trans (hl.sparse hm hs hc hz hd P hP hu)
  obtain ⟨j,w⟩ := window_exists (radius_large i) hl.large.width
  have he := hc.ready hs hm.large hm.fine hm.speed w hl.large.wide
  have hf := h.failure hz' hb hw.width hw.enough hl.wide.cap (point x) r
  have hg := hl.wide.dense hd hz' hl.endPt (he.closed z ⟨hz.1,hl.edge⟩)
  refine le_trans ?_ ((hf.trans (add_le_add_left hg _)).trans (hazard_bound i
    (le_trans (by decide) hw.large)))
  apply d.trial.statistic_mono hz'
  intro B
  by_cases ht : Good (point x) r n B <;> simp [bad,ht]

end Dyson.Bloch
