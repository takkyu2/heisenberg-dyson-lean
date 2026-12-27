module
public import Dyson.Core.OrbitLaw.Injective

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

def Far (r : ℕ) (f : α → α) (x : α) := ∀ n : Fin r, 0 < n.val → f^[n.val] x ≠ x

def flag (r : ℕ) (f : α → α) (x : α) := Ledger.one (Far r f x)

theorem Far.congr {f : α → α} {g : β → β} {x : α} {y : β}
    (he : ∀ n : Fin r, f^[n.val] x = x ↔ g^[n.val] y = y) :
    Far r f x ↔ Far r g y := forall_congr' fun n => imp_congr_right fun _ => not_congr (he n)

theorem Far.mono {f : α → α} {x : α} (hf : Far r f x) (hj : j ≤ r) : Far j f x :=
  fun n h => hf (n.castLE hj) h

section
variable [Fintype α] {a : Lift α} {x : α}

def onOrbit (a : Lift α) (x : α) (n : ℕ) : fiber a (orbit a x) :=
  ⟨a.perm^[n] x,by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',orbit_perm];exact ih⟩

theorem Far.card (hf : Far r a.perm x) : r ≤ length a (orbit a x) := by
  have he (i j : Fin r) (hij : i.val < j.val) : a.perm^[i.val] x ≠ a.perm^[j.val] x := by
    intro hh
    apply hf ⟨j.val-i.val,by omega⟩ (by dsimp;omega)
    apply a.perm.injective.iterate i.val
    rw [← iterate_add_apply,show i.val+(⟨j.val-i.val,by omega⟩:Fin r).val=j.val by dsimp;omega]
    exact hh.symm
  have hi : Injective (fun i : Fin r => onOrbit a x i.val) := by
    intro i j heq
    have h : a.perm^[i.val] x = a.perm^[j.val] x := congrArg Subtype.val heq
    rcases lt_trichotomy i.val j.val with hh|hh|hh
    · exact False.elim (he i j hh h)
    · exact Fin.ext hh
    exact False.elim (he j i hh h.symm)
  simpa only [Fintype.card_fin,length] using Fintype.card_le_of_injective _ hi

theorem length_le (hn : 0 < n) (h : a.perm^[n] x = x) : length a (orbit a x) ≤ n := by
  have hs : Surjective (fun i : Fin n => onOrbit a x i.val) := by
    intro y
    obtain ⟨j,hj⟩ := (orbit_eq.mp y.property.symm).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hj
    exact ⟨⟨j%n,Nat.mod_lt _ hn⟩,Subtype.ext
      ((IsPeriodicPt.iterate_mod_apply (show IsPeriodicPt a.perm n x from h) j).trans hj)⟩
  simpa only [Fintype.card_fin,length] using Fintype.card_le_of_surjective _ hs

theorem far_iff (r : ℕ) (a : Lift α) (x : α) :
    Far r a.perm x ↔ r ≤ length a (orbit a x) :=
  ⟨Far.card,fun hr n hn he => not_lt_of_ge (hr.trans (length_le hn he)) n.isLt⟩

theorem flag_eq (r : ℕ) (a : Lift α) (x : α) : flag r a.perm x = Mass.flag r a x := by
  unfold flag Ledger.one Mass.flag
  simp only [far_iff]

theorem mass_formula (r : ℕ) (a : Lift α) :
    longMass r a = (∑ x, flag r a.perm x) / Fintype.card α := by
  simp only [longMass,flag_eq,Mass.flag_sum]
end

theorem iter_local (v : Point) (n j : ℕ) : Local (fun ω => (probe n ω)^[j] v) := by
  induction j with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | succ j ih =>
    simp only [iterate_succ_apply']
    exact Local.chosen (g:=fun x ω => probe n ω x) ih (fun _ => probe_local _ _)

theorem far_family (v : Point) (r n : ℕ) : {ω | Far r (probe n ω) v} ∈ family := by
  have ht : Local (fun ω => fun i : Fin r => (probe n ω)^[i.val] v) := by
    choose D hD using fun i : Fin r => iter_local v n i.val
    refine ⟨univ.biUnion D,fun x y h => funext fun i => hD i x y fun j hj => ?_⟩
    exact h _ (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩)
  exact ht.family fun f => ∀ n : Fin r, 0 < n.val → f n ≠ v

theorem measurable_iterate (v : Point) (i : ℕ) :
    Measurable (fun ω => (motor ω)^[i] v) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [iterate_succ_apply']
    intro T _
    rw [show (fun ω => motor ω ((motor ω)^[i] v)) ⁻¹' T =
        ⋃ y : Point, {ω | (motor ω)^[i] v = y} ∩ {ω | motor ω y ∈ T} by ext;simp]
    exact MeasurableSet.iUnion fun y =>
      (measurableSet_eq_fun ih measurable_const).inter
        (measurable_motor y (Set.to_countable T).measurableSet)

theorem far_meas (v : Point) (r : ℕ) : MeasurableSet {ω | Far r (motor ω) v} := by
  unfold Far
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : 0 < i.val
  · simp only [hi,true_implies]
    exact (measurableSet_eq_fun (measurable_iterate v i.val) measurable_const).compl
  simp [hi]

theorem far_limit (hμ : Realizes s μ) (H : Ordered s) (v : Point) (r : ℕ) :
    Tendsto (fun n => (μ : Measure Ω).real {ω | Far r (view n ω) v}) atTop
      (𝓝 ((μ : Measure Ω).real {ω | Far r (motor ω) v})) := by
  apply local_limit (fun n => far_family _ _ _) (far_meas _ _)
  filter_upwards [stabilized hμ H] with ω hh
  have ht (i : ℕ) : ∀ᶠ n in atTop, (view n ω)^[i] v = (motor ω)^[i] v := by
    induction i with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ i ih =>
      filter_upwards [ih,hh ((motor ω)^[i] v)] with n hn he
      rw [iterate_succ_apply',iterate_succ_apply',hn,he]
  filter_upwards [eventually_all.mpr (fun i : Fin r => ht i.val)] with n hn
  exact Far.congr fun i => iff_of_eq (congrArg (· = v) (hn i))

end Dyson.Core.OrbitLaw
