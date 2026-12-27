module
public import Dyson.Core.Revelation.Error

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Dilute Sweeps
variable {i K j : ℕ} {u δ : ℝ}

theorem gate_open (h : x ∈ Set.Icc (0:ℝ) 1) : Real.exp (-x) ≤ 1-x/2 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have : 0 ≤ 1-x/2 := by linarith [h.2]
  exact le_trans (by nlinarith [h.1,h.2]) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp x) this)

def fugacity (L : ℕ) (c : ℝ) := Real.exp (-(c/(L:ℝ)^3))
def threshold (L i : ℕ) := 2*smallRate i*(L:ℝ)^3

theorem end_gate (i K : ℕ) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      fugacity (side n) c ≤ endPoint (side n) (smallRate i) K := by
  have ha := smallRate_pos i
  filter_upwards [eventually_ge_atTop ((128*(K:ℝ))/smallRate i),eventually_gt_atTop 0] with c he hc
  filter_upwards [side_volume.eventually (eventually_ge_atTop c)] with n hv
  rw [volume,Nat.cast_pow] at hv
  have h₁ : 0 < (side n:ℝ)^3 := hc.trans_le hv
  refine (gate_open ⟨div_nonneg hc.le h₁.le,(div_le_one h₁).mpr hv⟩).trans ?_
  rw [endPoint,Dilute.gap,volume,Nat.cast_pow]
  apply sub_le_sub_left
  rw [div_le_iff₀ ha] at he
  field_simp
  apply div_le_div_of_nonneg_right _ h₁.le
  linarith

theorem squeeze (hL : 3 ≤ L) (hs : Bracket s i) (hc : Cold i) (hl : Large L i)
    (hm : Mesh L s i j) (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L i))
    (hw : Wide L (smallRate i) K) (he : z ≤ endPoint L (smallRate i) K) :
    law (schedule hL (hm.interval hs) (slices i j)) z (rare (threshold L i)) ≤ (1/2)^K := by
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (edgeOf_lt _ _).le⟩
  let t := (many L (hm.interval hs) (slices i j)).trial
  have ht : t.event z (fun B => Dilute.cut L (smallRate i) < B.card) ≤ (1/2)^K := by
    refine t.dense_tail hz' hw.range.1 (separated L K) _ _ hw.pack ?_
    intro S ha hK
    have hn := card_pos.mp (hK.symm ▸ hw.length : 0 < S.card)
    have hf := hm.sparse hs hc hl hz (many_built L (hm.interval hs) (slices i j))
      hn (apart_sparse ha hK) (by rw [hK]; unfold endPoint at he; linarith)
    exact hf.trans_eq (by rw [hK])
  unfold rare
  rw [law_forget,assess_statistic]
  apply le_trans _ ht
  apply t.event_mono hz'
  intro B hB
  have := smallRate_pos i
  rw [Dilute.cut,Nat.floor_lt (by positivity),volume,Nat.cast_pow]
  unfold threshold at hB
  linarith

theorem sparse_control (hs : Bracket s i) (hc : Cold i) (hd : 0 < δ) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ (hL : 3 ≤ side n) (hp : dt s i j ∈ Set.Icc (0:ℝ) 1),
      law (schedule hL hp (slices i j)) (fugacity (side n) c) (rare (threshold (side n) i)) ≤ δ^2 := by
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_le_const (sq_pos_of_pos hd))).exists
  filter_upwards [end_gate i K,end_gate i (testsAt i)] with c he hf
  filter_upwards [he,hf,side_top.eventually hc.large,
    side_top.eventually (wide_eventually (smallRate_pos i) hc.small hK)] with n h₁ h₂ hl hw
  filter_upwards [mesh_eventually (side n) s i] with j hm
  intro hL hp
  exact (squeeze hL hs hc (hl inferInstance) hm ⟨(Real.exp_pos _).le,h₂⟩
    (hw inferInstance) h₁).trans hk

end Dyson.Core.Revelation
