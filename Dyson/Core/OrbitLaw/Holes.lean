module
public import Dyson.Core.OrbitLaw.Density

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

def hole (ω : Ω) (v : Point) := v ∉ periodicPts (motor ω)
def holes (ω : Ω) := {v | hole ω v}

theorem hole_iff (ω : Ω) (v : Point) : hole ω v ↔ ∀ r, Far r (motor ω) v := by
  rw [hole,mem_periodicPts]
  constructor
  · exact fun h _ n hn e => h ⟨_,hn,e⟩
  rintro h ⟨n,hn,he⟩
  exact h (n+1) ⟨n,by omega⟩ hn he

theorem hole_event (v : Point) :
    {ω | hole ω v} = ⋂ r, {ω | Far r (motor ω) v} := by
  ext ω
  simp [hole_iff]

theorem measurable_hole (v : Point) : MeasurableSet {ω | hole ω v} := by
  rw [hole_event]
  exact MeasurableSet.iInter (far_meas v)

theorem hole_shift (v w : Point) (ω : Ω) : hole ω (v+w) ↔ hole (shift v ω) w := by
  have ht (i : ℕ) : (motor ω)^[i] (v+w) = v + (motor (shift v ω))^[i] w := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih,motor_shift]
  rw [hole_iff,hole_iff]
  exact forall_congr' fun _ => Far.congr fun _ => by rw [ht,add_right_inj]

theorem C8 (hμ : Realizes s μ) (H : Ordered s) (v : Point) :
    (μ : Measure Ω).real {ω | hole ω v} = 2*m s := by
  have he : {ω | hole ω v} = shift v ⁻¹' {ω | hole ω 0} := by
    ext ω;simpa using hole_shift v 0 ω
  rw [he,(hμ.preserving H.warm.le _).measureReal_preimage (measurable_hole _).nullMeasurableSet,
    hole_event]
  let A := fun r => {ω | Far r (motor ω) 0}
  have hm : Antitone A := fun _ _ h _ hx => Far.mono hx h
  have ht := tendsto_measure_iInter_atTop (μ:=(μ : Measure Ω))
    (fun r => (far_meas 0 r).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  exact tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht) (density hμ H)

theorem along {ω : Ω} (hi : Injective (motor ω)) (v : Point) :
    hole ω (motor ω v) ↔ hole ω v := by
  rw [hole_iff,hole_iff]
  refine forall_congr' fun _ => Far.congr fun _ => ?_
  rw [← iterate_succ_apply,iterate_succ_apply',hi.eq_iff]

theorem no_repetition {ω : Ω} (hi : Injective (motor ω)) (hv : hole ω v) :
    Injective (fun i : ℕ => (motor ω)^[i] v) := by
  have hn (i j : ℕ) (h : i < j) (he : (motor ω)^[i] v = (motor ω)^[j] v) : False := by
    apply (hole_iff _ _).mp hv (j+1) ⟨j-i,by omega⟩ (by dsimp; omega)
    apply hi.iterate i
    change (motor ω)^[i] ((motor ω)^[j-i] v) = _
    rw [← iterate_add_apply,show i+(j-i)=j by omega,he]
  intro i j h
  exact le_antisymm (le_of_not_gt fun hh => hn _ _ hh h.symm)
    (le_of_not_gt fun hh => hn _ _ hh h)

end Dyson.Core.OrbitLaw
