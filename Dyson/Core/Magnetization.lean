module
public import Dyson.Core.Convex

/-! Spontaneous magnetization is the right derivative of the infinite
volume pressure. The order of limits is encoded by nested filters:
the finite-volume cutoff is allowed to depend on each fixed field. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Filter Topology

def m (s : ℝ) := derivWithin (phi s) (Set.Ioi 0) 0

variable {L : ℕ} [NeZero L] {s : ℝ}

theorem m_derivative (hs : 0 ≤ s) :
    HasDerivWithinAt (phi s) (m s) (Set.Ioi 0) 0 :=
  (phi_convex hs).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

theorem m_slope (hs : 0 ≤ s) :
    Tendsto (fun h => phi s h / h) (𝓝[>] (0:ℝ)) (𝓝 (m s)) := by
  have he := hasDerivWithinAt_iff_tendsto_slope.mp (m_derivative hs)
  have hI : Set.Ioi (0:ℝ) \ {0} = Set.Ioi 0 := by
    ext h
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact and_iff_left_of_imp (fun hpos => hpos.ne')
  rw [hI, show slope (phi s) 0 = fun h => phi s h / h by
    funext h; rw [slope_def_field, phi_zero, sub_zero, sub_zero]] at he
  exact he

theorem m_range (hs : 0 ≤ s) : 0 ≤ m s ∧ m s ≤ 1/2 := by
  have hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  constructor
  · exact ge_of_tendsto (m_slope hs) (hpos.mono (fun h hh => div_nonneg (phi_range hs h).1 hh.le))
  · apply le_of_tendsto (m_slope hs)
    filter_upwards [hpos] with h hh
    rw [div_le_iff₀ hh]
    exact (phi_range hs h).2.trans_eq (by rw [abs_of_pos hh]; ring)

theorem m_le_secant (hs : 0 ≤ s) {h : ℝ} (hh : 0 < h) : m s ≤ phi s h / h := by
  have he := (phi_convex hs).rightDeriv_le_slope_of_mem_interior
    (by simp) (Set.mem_univ h) hh
  simpa only [m, slope_def_field, phi_zero, sub_zero] using he

theorem secant_limit (hs : 0 ≤ s) :
    Tendsto (fun h => (phi s (2*h)-phi s h)/h) (𝓝[>] (0:ℝ)) (𝓝 (m s)) := by
  have ht : Tendsto (fun h : ℝ => 2*h) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (2:ℝ)) (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact mul_pos two_pos hh
  have he := (((m_slope hs).comp ht).const_mul (2:ℝ)).sub (m_slope hs)
  rw [show 2*m s - m s = m s by ring] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply]
  field_simp

theorem mL_secants (hs : 0 ≤ s) {h : ℝ} (hh : 0 < h) :
    phiL L s h / h ≤ mL L s h ∧ mL L s h ≤ (phiL L s (2*h)-phiL L s h) / h := by
  have hℓ := supporting (L := L) hs h 0
  have hr := supporting (L := L) hs h (2*h)
  rw [phiL_zero] at hℓ
  rw [div_le_iff₀ hh, le_div_iff₀ hh]
  constructor <;> linarith

theorem ordered_magnetization (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, |mL (side n) s h - m s| < ε := by
  have h₁ := (m_slope hs).eventually (eventually_gt_nhds (show m s - ε < m s by linarith))
  have h₂ := (secant_limit hs).eventually (eventually_lt_nhds (show m s < m s + ε by linarith))
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with h (hh : 0 < h) h₁' h₂'
  have hl := ((phi_limit s h).div_const h).eventually (eventually_gt_nhds h₁')
  have hr := (((phi_limit s (2*h)).sub (phi_limit s h)).div_const h).eventually
    (eventually_lt_nhds h₂')
  filter_upwards [hl,hr] with n hn hn'
  obtain ⟨ha,hb⟩ := mL_secants (L := side n) hs hh
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem tilt_cutoff (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      ∀ᶠ n in atTop, phiL (side n) s h < h * (m s + ε) := by
  have hl := (m_slope hs).eventually (eventually_lt_nhds (show m s < m s + ε by linarith))
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hp,hu,he⟩ := (hpos.and (hh.and hl)).exists
  refine ⟨h,hp,hu.le,(phi_limit s h).eventually (eventually_lt_nhds ?_)⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hp).mp he

end Dyson.Core
