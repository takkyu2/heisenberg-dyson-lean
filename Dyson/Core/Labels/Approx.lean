module
public import Dyson.Core.Labels.Test

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}
open Dyson.Core.Geometry Process MeasureTheory
variable [NeZero q] {μ : ProbabilityMeasure Ω}
variable {v : Point}
variable {F : Ω → (ι → Bool) → ℝ} {w : ι → Point}

theorem local_short (w : ι → Point) (r n : ℕ) : Local (shortMarks r n w) := by
  choose D hD using fun i => far_family (w i) r n
  exact ⟨univ.biUnion D,fun x y h => funext fun i =>
    decide_eq_decide.mpr (hD i x y (fun j hj =>
      h j (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩)))⟩

theorem short_test (hf : Local F) (w : ι → Point) (r n : ℕ) :
    Local (fun ω => F ω (shortMarks r n w ω)) :=
  hf.pair (local_short w r n) fun f x => f x

theorem test_meas (hf : Local F) (g : Ω → ι → Bool) (hg : Measurable g) :
    Measurable (fun ω => F ω (g ω)) := by
  intro T hT
  have he : (fun ω => F ω (g ω)) ⁻¹' T =
      ⋃ x, {ω | g ω = x} ∩ {ω | F ω x ∈ T} := by ext;simp
  rw [he]
  exact MeasurableSet.iUnion fun x => (measurableSet_eq_fun hg measurable_const).inter
    (Process.measurable (hf.family fun f => f x ∈ T))

theorem bool_meas (P : Ω → Prop) [DecidablePred P] (hp : MeasurableSet {ω | P ω}) :
    Measurable (fun ω => decide (P ω)) := by
  have he : (fun ω => decide (P ω)) = ({ω | P ω}.piecewise (fun _ => true) (fun _ => false)) := by
    funext ω
    by_cases h : P ω <;> simp [Set.piecewise,h]
  rw [he]
  exact Measurable.piecewise hp measurable_const measurable_const

def read (μ : ProbabilityMeasure Ω) (F : Ω → (ι → Bool) → ℝ) (g : Ω → ι → Bool) :=
  ∫ ω, F ω (g ω) ∂(μ : Measure Ω)

theorem close {G : ℕ → Ω → ι → Bool} {g : Ω → ι → Bool}
    (hf : Local F) (hF : ∀ ω b, |F ω b| ≤ 1)
    (hg : ∀ n, Measurable (G n)) (he : ∀ᵐ ω ∂(μ : Measure Ω),
      ∀ i, ∀ᶠ n in atTop, G n ω i = g ω i) :
    Tendsto (fun n => read μ F (G n)) atTop (𝓝 (read μ F g)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (test_meas hf _ (hg n)).aestronglyMeasurable)
    (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hF _ _))
  filter_upwards [he] with ω hω
  exact tendsto_const_nhds.congr' ((eventually_all.mpr hω).mono fun n hn =>
    congrArg (F ω) (funext hn).symm)

theorem stretch_limit (hμ : Realizes s μ) (H : Ordered s) (hf : Local F)
    (hF : ∀ ω b, |F ω b| ≤ 1) (w : ι → Point) (r : ℕ) :
    Tendsto (fun n => read μ F (shortMarks r (zoom n) w)) atTop (𝓝 (read μ F (stretch r w))) := by
  refine close hf hF (fun _ => (local_short _ _ _).meas) ?_
  filter_upwards [stabilized hμ H] with ω hω
  intro i
  have ht (j : ℕ) : ∀ᶠ n in atTop, (view n ω)^[j] (w i) = (motor ω)^[j] (w i) := by
    induction j with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ j ih =>
      filter_upwards [ih,hω ((motor ω)^[j] (w i))] with n hn he
      rw [iterate_succ_apply',iterate_succ_apply',hn,he]
  filter_upwards [eventually_all.mpr (fun j : Fin r => ht j.val)] with n hn
  exact decide_eq_decide.mpr (Far.congr fun j => iff_of_eq (congrArg (· = w i) (hn j)))

theorem full_limit (μ : ProbabilityMeasure Ω) (hf : Local F)
    (hF : ∀ ω b, |F ω b| ≤ 1) (w : ι → Point) :
    Tendsto (fun r => read μ F (stretch r w)) atTop (𝓝 (read μ F (full w))) := by
  refine close hf hF (fun r => Measurable.of_eval fun i => bool_meas _ (far_meas (w i) r)) ?_
  refine Eventually.of_forall fun ω i => ?_
  by_cases h : hole ω (w i)
  · exact Eventually.of_forall fun r => by simp [stretch,full,h,(hole_iff _ _).mp h r]
  obtain ⟨r,hr⟩ := not_forall.mp ((hole_iff _ _).not.mp h)
  filter_upwards [eventually_ge_atTop r] with n hn
  have he : ¬Far n (motor ω) (w i) := fun hp => hr (hp.mono hn)
  simp [full,stretch,he,h]

end Dyson.Core.Labels
