module
public import Dyson.Core.OrbitLaw.Stabilize

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

theorem local_limit {D : ℕ → Set Ω} (hd : ∀ n, D n ∈ family) (ha : MeasurableSet A)
    (he : ∀ᵐ ω ∂(μ : Measure Ω), ∀ᶠ n in atTop, ω ∈ D n ↔ ω ∈ A) :
    Tendsto (fun n => (μ : Measure Ω).real (D n)) atTop (𝓝 ((μ : Measure Ω).real A)) := by
  simp_rw [← integral_indicator_one ha,← integral_indicator_one (Process.measurable (hd _))]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (indicator_integrable μ _ (hd n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
  · by_cases hx : x ∈ D n <;> simp [hx]
  filter_upwards [he] with ω h
  exact tendsto_const_nhds.congr' (h.mono fun n hn => by simp [Set.indicator,hn])

theorem distinct (h : v ≠ w) : ∀ᶠ n in atTop, proj (side n) v ≠ proj (side n) w := by
  have he : ∀ᶠ r in atTop, near v w r := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop ((v i - w i).natAbs)] with m hm
    omega
  obtain ⟨r,hr⟩ := he.exists
  filter_upwards [eventually_gt_atTop r] with m hm
  exact fun hh => h (lift_square (near_self v 0) hr (by unfold side; omega) hh)

theorem collide (hμ : Realizes s μ) (H : Ordered s) (h : v ≠ w) (j : ℕ) :
    (μ : Measure Ω).real {ω | probe j ω v = probe j ω w} ≤ err s (j+1) + err s (j+1) := by
  have ha := ((probe_local v j).pair (probe_local w j) Prod.mk).family (fun p => p.1 = p.2)
  apply le_of_tendsto (chance_local ha hμ H)
  filter_upwards [res_mul (j+1) (by omega),distinct h] with n hn he
  refine le_trans ?_ (add_le_add (accuracy (L:=side n) H.warm.le le_rfl hn v)
    (accuracy (L:=side n) H.warm.le le_rfl hn w))
  rw [← clock_add]
  apply clock_mono H.warm.le 0
  intro u
  have hn := u.1.injective.ne he
  change Ledger.one (probe j (code u) v = probe j (code u) w) ≤ _
  unfold miss Ledger.one
  split_ifs <;> grind

theorem injective (hμ : Realizes s μ) (H : Ordered s) :
    ∀ᵐ ω ∂(μ : Measure Ω), Injective (motor ω) := by
  suffices ∀ᵐ ω ∂(μ : Measure Ω), ∀ v w, motor ω v = motor ω w → v=w by
    exact this.mono fun _ he _ _ => he _ _
  simp only [ae_all_iff]
  intro v w
  by_cases h : v=w
  · exact Eventually.of_forall fun _ _ => h
  let A := {ω | motor ω v = motor ω w}
  let D := fun n => {ω | view n ω v = view n ω w}
  have hd (n) : D n ∈ family :=
    ((probe_local v (zoom n)).pair (probe_local w (zoom n)) Prod.mk).family (fun p => p.1 = p.2)
  have ha : MeasurableSet A := measurableSet_eq_fun (measurable_motor v) (measurable_motor w)
  have hl : Tendsto (fun n => (μ : Measure Ω).real (D n)) atTop (𝓝 ((μ : Measure Ω).real A)) := by
    apply local_limit hd ha
    filter_upwards [stabilized hμ H] with ω he
    filter_upwards [he v,he w] with n hv hw
    simp only [D,A,Set.mem_ofPred_eq,hv,hw]
  have ht := (budget s).tendsto_atTop_zero
  have hc := le_of_tendsto_of_tendsto' hl (ht.add ht) fun _ => collide hμ H h _
  rw [add_zero] at hc
  have hz : (μ : Measure Ω) A = 0 := by
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (hc.antisymm measureReal_nonneg)
  apply ae_iff.mpr
  exact measure_mono_null (fun ω hn => by simp only [Set.mem_ofPred_eq,not_forall] at hn; exact hn.choose) hz

theorem onto (hμ : Realizes s μ) (H : Ordered s) :
    ∀ᵐ ω ∂(μ : Measure Ω), Surjective (motor ω) := by
  change ∀ᵐ ω ∂(μ : Measure Ω), ∀ y, ∃ x, motor ω x = y
  rw [ae_all_iff]
  intro y
  let P := fun x => {ω | motor ω x = y}
  let Q := fun v => {ω | motor ω 0 = v}
  have hp (x) : MeasurableSet (P x) := measurableSet_eq_fun (measurable_motor x) measurable_const
  have hq (v) : MeasurableSet (Q v) := measurableSet_eq_fun (measurable_motor 0) measurable_const
  have ht (x) : (μ : Measure Ω) (P x) = (μ : Measure Ω) (Q (y-x)) := by
    have he : P x = shift x ⁻¹' Q (y-x) := by
      ext ω
      have hh := motor_shift ω x 0
      rw [add_zero] at hh
      change motor ω x = y ↔ motor (shift x ω) 0 = y-x
      rw [hh,eq_sub_iff_add_eq,add_comm]
    rw [he,(hμ.preserving H.warm.le _).measure_preimage (hq _).nullMeasurableSet]
  have hd : Pairwise (Function.onFun (AEDisjoint (μ : Measure Ω)) P) := by
    intro x z h
    change (μ : Measure Ω) (P x ∩ P z) = 0
    apply measure_mono_null _ (ae_iff.mp (injective hμ H))
    exact fun ω (he : motor ω x = y ∧ motor ω z = y) hinj =>
      h (hinj (he.1.trans he.2.symm))
  have hf : Pairwise (Function.onFun Disjoint Q) := fun v w h =>
    Set.disjoint_left.mpr (fun _ hv hw => h (Eq.trans (Eq.symm hv) hw))
  have hu : ⋃ x, Q x = Set.univ := Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨_,rfl⟩
  rw [ae_iff_measure_eq]
  · rw [Set.ofPred_exists,measure_iUnion₀ hd (fun i => (hp i).nullMeasurableSet)]
    simp_rw [ht]
    exact ((Equiv.subLeft y).tsum_eq fun v => (μ : Measure Ω) (Q v)).trans
      ((measure_iUnion hf hq).symm.trans (congrArg _ hu))
  rw [Set.ofPred_exists]
  exact (MeasurableSet.iUnion hp).nullMeasurableSet

theorem bijective (hμ : Realizes s μ) (H : Ordered s) :
    ∀ᵐ ω ∂(μ : Measure Ω), Bijective (motor ω) :=
  (injective hμ H).and (onto hμ H)

end Dyson.Core.OrbitLaw
