module
public import Dyson.Core.Conduct.Discard

@[expose] public section
noncomputable section
namespace Dyson.Core.Conduct
open Finset Matrix Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Enclosure (Link Graph network edge Spans origin neighbor)
open Extension (Band arrow stop cut diff fourth)
open Tie (smooth)
open Shelves (Well Width Booked)
open Dilute (Bracket)
open Probe (ahead prob)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {m k j N : ℕ} {s τ C ε : ℝ}
variable {M : Model} {a : Root M} {u v w : Point} {G : Graph}
variable {F D : Root M → ℝ}

theorem nonzero (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {x : ℝ}
    (hx : Tendsto Pointed.response (together hs) (𝓝 x)) : 0 < x := by
  obtain ⟨η,hη,ht⟩ := Tie.tiny 1 (cap m s) (by norm_num : (0:ℝ) < 1/4)
  rw [one_mul] at ht
  obtain ⟨N,τ,hτ,hN⟩ := Enclosure.common hs hc hw H small_axis
    (lt_min hη (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨c,hc',hd⟩ := bound hτ N
  have hl : 1/2 ≤ c*(cube 0 N).card * √(2*x) := by
    apply ge_of_tendsto (((hx.const_mul 2).sqrt).const_mul (c*(cube 0 N).card))
    filter_upwards [hN,Shelves.booked hs hc hw H,late hs hc hw H] with M hm hb hu
    have h := mean_bound hb hu hm.le hc' hd
    have hv := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt
      (min_le_left η (1/4)))) hu.1
    linarith only [ht,h,hv,min_le_right η (1/4)]
  by_contra! hx'
  rw [sqrt_eq_zero_of_nonpos (by linarith : 2*x ≤ 0),mul_zero] at hl
  norm_num at hl

theorem positive : ∀ᶠ s : ℝ in atTop, 0 < stiffness s := by
  filter_upwards [Dilute.bracket_eventually Arch.ready,FieldLaw.late,Sizing.zero_axis] with s hu H ha
  obtain ⟨m,hs,hc⟩ := hu
  obtain ⟨k,hw⟩ := Shelves.width_exists hs
  obtain ⟨x,hx⟩ := Limit.settles hs hc hw H
  have hp := (stage_response hs wide.pos).mp (tendsto_sup.mp hx).1
  simp only [weak,div_mul_cancel₀ _ (volume_pos _).ne'] at hp
  have ht := hp.sub ha.2.2
  simp only [sub_sub_cancel,sub_zero] at ht
  have hk := Polar.restrict_limit (g:=fun j => 3/2 * Dyson.Core.A (side j) 1 s) ht
  rw [stiffness,hk.limUnder_eq]
  exact nonzero hs hc hw H hx

/-- Strict positivity using only the common core, independently of the low temperature series. -/
theorem winding : ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, 0 < β → β*t = s →
    Limit.WindingLimit β t ∧ 0 < Limit.K β t := by
  filter_upwards [Limit.winding,positive] with s hw hp β t hb he
  refine ⟨hw β t he,?_⟩
  rw [Limit.K,he]
  exact div_pos hp hb

end Dyson.Core.Conduct
