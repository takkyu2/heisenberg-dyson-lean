module
public import Dyson.Core.Dilute.Continuous

/-! Spontaneous magnetization without an ordering hypothesis.
The side limit comes first, with the field held strictly positive. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Topology HalfPlane Sweeps Sweeps.Circuit Exposure Finset

variable {L i : ℕ} [NeZero L] {s h : ℝ}

theorem density_bound (hs : Bracket s i) (hc : Cold i) (hl : Large L i)
    (hz : Real.exp (-h) ∈ Set.Icc (0:ℝ) (edgeOf L i)) :
    avoidDensity L s h ≤ rateAt L i (Real.exp (-h)) := by
  have he (x : Site L) : avoidProb L s h x ≤ rateAt L i (Real.exp (-h)) := by
    rw [← heat_singleton]
    exact (Pinned.free hs.pos.le).one hs hc hl hz x
  rw [avoidDensity,div_le_iff₀ (volume_pos _)]
  exact (sum_le_card_nsmul _ _ _ (fun x _ => he x)).trans_eq
    (by rw [card_univ,volume,nsmul_eq_mul,Nat.cast_pow,mul_comm])

theorem side_top : Tendsto side atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ side n by unfold side; omega) tendsto_id

theorem side_volume : Tendsto (fun n => (Fintype.card (Site (side n)):ℝ)) atTop atTop := by
  refine tendsto_atTop_mono ?_ side_limit
  intro n
  rw [volume,Nat.cast_pow]
  exact le_self_pow₀ (by exact_mod_cast NeZero.pos (side n)) (by decide)

theorem fixed_field (hs : Bracket s i) (hc : Cold i) (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, avoidDensity (side n) s h ≤ ε + amplitude * fineRate i := by
  have hz := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ht : Tendsto (fun n => modeTerm (side n) 1 (Real.exp (-h))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 8*((1:ℕ):ℝ))).div_atTop
      (side_volume.const_mul_atTop (sub_pos.mpr hz))
  filter_upwards [side_top.eventually hc.large,
    side_top.eventually (end_eventually (smallRate_pos i) hz (testsAt i)),
    ht.eventually_le_const he] with n hl hu hm
  exact (density_bound hs hc (hl inferInstance) ⟨(Real.exp_pos _).le,hu inferInstance⟩).trans
    (add_le_add hm le_rfl)

theorem Bracket.magnetization (hs : Bracket s i) (hc : Cold i) :
    1 - 2*m s ≤ amplitude * fineRate i := by
  by_contra! h
  let ε := (1-2*m s - amplitude*fineRate i)/3
  have he : 0 < ε := by unfold ε; linarith
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hl⟩ := (hp.and (limit_density hs.pos.le he)).exists
  obtain ⟨n,hn,hb⟩ := (hl.and (fixed_field hs hc hh he)).exists
  unfold ε at hn hb
  linarith [(abs_lt.mp hn).1]

theorem Cold.ordered (hc : Cold i) (hs : Bracket s i) : (95:ℝ)/192 ≤ m s := by
  have hh := dyad_pos i
  have hb : amplitude * fineRate i ≤ 1/96 := by
    rw [fineRate,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hc.enough,pow_le_pow_right₀ (dyad_ge i) (by decide : 5 ≤ 12)]
  linarith [hs.magnetization hc]

theorem Bracket.physical (hs : Bracket s i) :
    s^(3/2:ℝ) ≤ ((2:ℝ)^88)^(3/2:ℝ) * dyad i ^ 12 := by
  apply (Real.rpow_le_rpow hs.pos.le hs.2 (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq
  have hi := dyad_pos i
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast (dyad i) 8,
    ← Real.rpow_mul hi.le,show ((8:ℕ):ℝ)*(3/2) = ((12:ℕ):ℝ) by norm_num,Real.rpow_natCast]

def Cmag := amplitude * ((2:ℝ)^88)^(3/2:ℝ)

theorem Cmag_pos : 0 < Cmag := by have := amplitude_pos; unfold Cmag; positivity

theorem Bracket.deficit (hs : Bracket s i) (hc : Cold i) :
    0 ≤ 1/2-m s ∧ 1/2-m s ≤ Cmag / s^(3/2:ℝ) := by
  have he := sub_nonneg.mpr (m_range hs.pos.le).2
  refine ⟨he,le_trans (b := amplitude * fineRate i)
    (by linarith [hs.magnetization hc]) ?_⟩
  have hi := dyad_pos i
  have ht := hs.pos
  rw [fineRate,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),Cmag]
  exact (mul_le_mul_of_nonneg_left hs.physical amplitude_pos.le).trans_eq
    (mul_assoc ..).symm

theorem spontaneous : ∀ᶠ s : ℝ in atTop, 0 < m s ∧ 0 ≤ 1/2-m s ∧
    1/2-m s ≤ Cmag / s^(3/2:ℝ) := by
  filter_upwards [bracket_eventually cold_eventually] with s hs
  obtain ⟨i,hi,hc⟩ := hs
  exact ⟨(by linarith [hc.ordered hi]),hi.deficit hc⟩

end Dyson.Core.Dilute
