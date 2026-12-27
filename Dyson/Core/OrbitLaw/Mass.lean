module
public import Dyson.Core.OrbitLaw.Average

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

def tail (μ : ProbabilityMeasure Ω) (r : ℕ) :=
  (μ : Measure Ω).real {ω | Far r (motor ω) 0}

theorem local_flag (hμ : Realizes s μ) (H : Ordered s) (n r : ℕ)
    {j : I → ℕ} {f : I → ℝ} (hj : Tendsto j l atTop)
    (hp : ∀ᶠ i in l, 0 ≤ f i) (ht : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => clock s (f i) (fun u : Room (side (j i)) (res (j i)) =>
      flag r (probe n (code u)) 0)) l
      (𝓝 ((μ : Measure Ω).real {ω | Far r (probe n ω) 0})) := by
  have ha := far_family 0 r n
  let A := {ω | Far r (probe n ω) 0}
  have ht' : Local (A.indicator (1 : Ω → ℝ)) := by
    obtain ⟨D,hD⟩ := ha
    exact ⟨D,fun x y h => by simp [Set.indicator,show x ∈ A ↔ y ∈ A from hD x y h]⟩
  have hh := ht'.test (b:=fun i => res (j i)) hμ H hj
    (fun d hd => hj.eventually (res_mul d hd)) hp ht
  rw [integral_indicator_one (Process.measurable ha)] at hh
  exact hh

theorem bulk_limit (hμ : Realizes s μ) (H : Ordered s) (r : ℕ)
    {j : I → ℕ} {f : I → ℝ} (hj : Tendsto j l atTop)
    (hp : ∀ᶠ i in l, 0 ≤ f i) (ht : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => bulk r s (f i) (side (j i))) l (𝓝 (tail μ r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hb := (budget s).tendsto_atTop_zero.const_mul (r:ℝ)
  rw [mul_zero] at hb
  have he' : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hn'⟩ := ((hb.eventually (gt_mem_nhds he')).and
    (Metric.tendsto_nhds.mp (far_limit hμ H 0 r) _ he')).exists
  filter_upwards [hp,hj.eventually (res_mul (zoom n+1) (by omega)),
    hj.eventually (eventually_gt_atTop (r*(zoom n+1))),
    Metric.tendsto_nhds.mp (local_flag hμ H (zoom n) r hj hp ht) _ he'] with i hi hq hl hw
  have ha := comparison H.warm.le hi hq (r:=r) (L:=side (j i)) (by unfold side; omega)
  rw [Real.dist_eq] at hn' hw ⊢
  unfold view at hn'
  unfold tail
  exact (abs_sub_le _ _ _).trans_lt (lt_of_lt_of_le
    (add_lt_add (ha.trans_lt hn) ((abs_sub_le _ _ _).trans_lt (add_lt_add hw hn'))) (by linarith))

theorem bulk_zero (hμ : Realizes s μ) (H : Ordered s) (r : ℕ) :
    Tendsto (fun n => bulk r s 0 (side n)) atTop (𝓝 (tail μ r)) :=
  bulk_limit hμ H _ tendsto_id (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds

theorem upper_mass (hs : 0 ≤ s) (ε : ℝ) (r : ℕ) :
    clock s 0 (fun u : Room L 1 => Ledger.one (2*Dyson.Core.m s + ε <
      longMass r (HalfPlane.plain u.1))) = massUpper L s ε r := by
  let G := fun τ : Equiv.Perm (Site L) =>
    Ledger.one (2*Dyson.Core.m s+ε < longMass r (HalfPlane.plain τ))
  rw [zero_clock hs G,← (Thinning.base_sum hs G).tsum_eq]
  unfold massUpper Dyson.Core.prob
  apply tsum_congr
  intro ω
  rw [Set.indicator]
  simp [G,Mass.length_plain (run bond ω),mul_ite,Ledger.one]
  congr 1

end Dyson.Core.OrbitLaw
