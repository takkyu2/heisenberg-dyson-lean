module
public import Dyson.Core.OrbitLaw.Mass

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

variable {ε : ℝ}

theorem unit (L r : ℕ) [NeZero L] (π : Equiv.Perm (Site L)) :
    longMass r (HalfPlane.plain π) ∈ Set.Icc (0:ℝ) 1 := by
  have hc : (0:ℝ) < Fintype.card (Site L) := by positivity
  exact ⟨div_nonneg (long_bounds _ _).1 hc.le,div_le_one_of_le₀ (long_bounds _ _).2 hc.le⟩

theorem below (hs : 0 ≤ s) (he : 0 < ε) (r L : ℕ) [NeZero L] :
    2*m s-ε ≤ bulk r s 0 L + Mass.massLower L s ε r := by
  rw [bulk,← missing_mass (k:=1) hs,← clock_add,← clock_const (L:=L) (k:=1) hs 0 (2*m s-ε)]
  refine clock_mono hs _ fun u => ?_
  rw [missing]
  split
  · linarith [(unit L r u.1).1,(m_range hs).2]
  next h => linarith

theorem above (hs : 0 ≤ s) (he : 0 < ε) (r L : ℕ) [NeZero L] :
    bulk r s 0 L ≤ 2*m s+ε + massUpper L s ε r := by
  rw [bulk,← upper_mass hs]
  refine le_trans ?_ (congrArg (· + _) (clock_const (L:=L) (k:=1) hs 0 (2*m s+ε))).le
  rw [← clock_add]
  refine clock_mono hs _ fun u => ?_
  dsimp only [Ledger.one]
  split
  · linarith [(unit L r u.1).2,(m_range hs).1]
  next h => linarith

theorem density_floor (hμ : Realizes s μ) (H : Ordered s) (hr : 0 < r) :
    2*m s ≤ tail μ r := by
  by_contra! hh
  let d := (2*m s - tail μ r)/3
  have hd : 0 < d := by unfold d;linarith
  obtain ⟨n,hn,hn'⟩ := ((mass_small H.lower hd hr hd).and
    ((bulk_zero hμ H r).eventually (gt_mem_nhds (show tail μ r < tail μ r+d by linarith)))).exists
  have := below H.warm.le hd r (side n)
  unfold d at *
  linarith

theorem density_cap (hμ : Realizes s μ) (H : Ordered s) (he : 0 < ε) :
    ∀ᶠ r in atTop, tail μ r ≤ 2*m s+ε := by
  obtain ⟨c,hc,r₀,_,hn⟩ := H.upper _ he
  have ht := Real.tendsto_exp_atBot.comp
    (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp side_limit).const_mul_atTop_of_neg
      (neg_neg_of_pos hc))
  filter_upwards [eventually_ge_atTop r₀] with r hr
  rw [← add_zero (2*m s+ε)]
  apply le_of_tendsto_of_tendsto (bulk_zero hμ H r) (ht.const_add _)
  exact hn.mono fun n h =>
    (above H.warm.le he r (side n)).trans (add_le_add le_rfl (h r hr))

theorem density (hμ : Realizes s μ) (H : Ordered s) :
    Tendsto (tail μ) atTop (𝓝 (2*m s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop 0,density_cap hμ H (half_pos he)] with r hr hu
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (density_floor hμ H hr))]
  linarith

end Dyson.Core.OrbitLaw
