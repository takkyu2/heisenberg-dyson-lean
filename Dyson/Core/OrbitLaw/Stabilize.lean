module
public import Dyson.Core.OrbitLaw.Probe

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

open scoped ENNReal

theorem chance_local (ha : A ∈ family) (hμ : Realizes s μ) (H : Ordered s) :
    Tendsto (fun n => clock s 0 (fun u : Room (side n) (res n) => Ledger.one (code u ∈ A)))
      atTop (𝓝 ((μ : Measure Ω).real A)) := by
  have ht : Local (A.indicator (1 : Ω → ℝ)) := by
    obtain ⟨D,hD⟩ := ha
    exact ⟨D,fun x y h => by simp [Set.indicator,hD x y h]⟩
  have hh := ht.sample hμ H
  rw [integral_indicator_one (Process.measurable ha)] at hh
  simpa only [Set.indicator,Pi.one_apply,Ledger.one] using hh

theorem changing (hμ : Realizes s μ) (H : Ordered s) (v : Point) (n j : ℕ) :
    (μ : Measure Ω).real {ω | probe n ω v ≠ probe j ω v} ≤ err s (n+1) + err s (j+1) := by
  have ha := ((probe_local v n).pair (probe_local v j) Prod.mk).family (fun p => p.1 ≠ p.2)
  apply le_of_tendsto (chance_local ha hμ H)
  filter_upwards [res_mul (n+1) (by omega),res_mul (j+1) (by omega),
    eventually_gt_atTop (n+j+2)] with q hq hr hl
  exact clash H.warm.le le_rfl hq hr (by unfold side;omega) v

def zoom (n : ℕ) := 2^n-1
@[simp] theorem zoom_succ (n : ℕ) : zoom n + 1 = 2^n :=
  Nat.sub_add_cancel (show 1 ≤ 2^n by exact Nat.one_le_pow _ _ (by decide))

theorem budget (s : ℝ) : Summable (fun n => err s (zoom n+1)) := by
  simp only [zoom_succ,err,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,← inv_pow]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_left _

def view (n : ℕ) := probe (zoom n)

theorem changes (hμ : Realizes s μ) (H : Ordered s) (v : Point) :
    ∀ᵐ ω ∂(μ : Measure Ω), ∀ᶠ n in atTop, view n ω v = view (n+1) ω v := by
  let A (n : ℕ) := {ω | view n ω v ≠ view (n+1) ω v}
  have hu : Summable (fun n => (μ : Measure Ω).real (A n)) :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun _ => changing hμ H v _ _) ((budget s).add ((budget s).comp_injective
        (show Injective (fun n : ℕ => n+1) from fun _ _ he => Nat.succ.inj he)))
  have ht := ENNReal.ofReal_ne_top (r:=∑' n, (μ : Measure Ω).real (A n))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hu] at ht
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  simpa only [A,Set.mem_ofPred_eq,not_not] using ae_eventually_notMem (s:=A) ht

def motor (ω : Ω) (v : Point) :=
  if h : ∃ y, ∀ᶠ n in atTop, view n ω v = y then h.choose else v

theorem stabilized (hμ : Realizes s μ) (H : Ordered s) :
    ∀ᵐ ω ∂(μ : Measure Ω), ∀ v, ∀ᶠ n in atTop, view n ω v = motor ω v := by
  rw [ae_all_iff]
  intro v
  filter_upwards [changes hμ H v] with ω he
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have ht : ∃ y, ∀ᶠ n in atTop, view n ω v = y := by
    refine ⟨view N ω v,eventually_atTop.2 ⟨N,fun n hn => ?_⟩⟩
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).symm.trans ih
  rw [motor,dite_eq_left ht]
  exact ht.choose_spec

theorem motor_shift (ω : Ω) (v w : Point) :
    motor ω (v+w) = v + motor (shift v ω) w := by
  have he : ∀ n, view n ω (v+w) = v + view n (shift v ω) w :=
    fun _ => probe_shift _ _ _ _
  unfold motor
  split
  next h =>
    have ht : ∃ y, ∀ᶠ n in atTop, view n (shift v ω) w = y := by
      refine ⟨-v+h.choose,?_⟩
      filter_upwards [h.choose_spec] with n hn
      rw [← hn,he,neg_add_cancel_left]
    rw [dite_eq_left ht]
    obtain ⟨n,hn,hn'⟩ := (h.choose_spec.and ht.choose_spec).exists
    rw [← hn,← hn',he]
  next h =>
    rw [dite_eq_right]
    rintro ⟨y,hy⟩
    exact h ⟨v+y,hy.mono (fun n hn => by rw [he,hn])⟩

theorem measurable_motor (v : Point) : Measurable (fun ω => motor ω v) := by
  let C (y : Point) := {ω | ∀ᶠ n in atTop, view n ω v = y}
  have hc (y : Point) : MeasurableSet (C y) := by
    simp only [C,eventually_atTop]
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases h : n ≤ i
    · simp only [h,true_implies]
      exact Process.measurable ((probe_local v (zoom i)).family (· = y))
    simp [h]
  intro A _
  have he : (fun ω => motor ω v) ⁻¹' A =
      (⋃ y ∈ A, C y) ∪ (if v ∈ A then (⋃ y, C y)ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_iUnion,motor]
    split
    next h =>
      have hh : ω ∈ ⋃ y, C y := Set.mem_iUnion.mpr ⟨_,h.choose_spec⟩
      have hm : ∀ y, ω ∈ C y → y = h.choose := by
        intro y hy
        obtain ⟨i,h₁,h₂⟩ := (h.choose_spec.and hy).exists
        exact h₂.symm.trans h₁
      split_ifs <;> simp only [Set.mem_compl_iff,hh,not_true_eq_false,Set.notMem_empty,or_false] <;>
        exact ⟨fun ha => ⟨_,ha,h.choose_spec⟩,fun ⟨y,ha,hc⟩ => hm _ hc ▸ ha⟩
    next h =>
      have hh : ∀ y, ω ∉ C y := fun _ hy => h ⟨_,hy⟩
      split_ifs <;> simp_all only [Set.mem_compl_iff,Set.mem_iUnion,Set.notMem_empty,
        exists_false,or_false,false_or,not_false_eq_true]
  rw [he]
  refine (MeasurableSet.biUnion (Set.to_countable A) (fun i _ => hc i)).union ?_
  split
  · exact (MeasurableSet.iUnion hc).compl
  exact MeasurableSet.empty

end Dyson.Core.OrbitLaw
