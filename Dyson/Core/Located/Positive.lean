module
public import Dyson.Core.Located.Limit

@[expose] public section
noncomputable section
namespace Dyson.Core.Located
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw Labels Dyson.Core.Geometry Process
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {a : Lift α} {B : Finset α} {l : Filter I} {w : ι → Point}

def event (S T : Finset Point) (G : Ω → ℝ) : Trial L q :=
  fun u x B => G (atSite u x) *
    Ledger.one ((∀ v ∈ S, locate x v ∈ B) ∧ (∀ v ∈ T, locate x v ∉ B))

theorem split (S T : Finset Point) (G : Ω → ℝ) (v : Point) :
    event (L:=L) (q:=q) S (insert v T) G = event S T G - event (insert v S) T G := by
  funext u x B
  simp only [event,forall_mem_insert,Pi.sub_apply,Ledger.one]
  split_ifs <;> simp_all

theorem fixed_event (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) (S T : Finset Point)
    {G : Ω → ℝ} (hg : Local G) (hG : ∀ ω, |G ω| ≤ 1) :
    converges (fun j => R (L:=side j) (q:=res j) s h (event S T G)) := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    apply (fixed_set hs hh S hg hG).congr
    intro j
    congr 1
    funext u x B
    simp [event,withSet,allSeen,image_subset_iff]
  | @insert v T _ ih =>
    exact ((ih S).sub (ih (insert v S))).congr fun j => by rw [split,map_sub]

def P (w : ι → Point) (b : ι → Bool) (d : Bool) :=
  (univ.filter (fun i => b i = d)).image w

variable {F : Ω → (ι → Bool) → ℝ}

theorem pattern (w : ι → Point) (F : Ω → (ι → Bool) → ℝ) (b : ι → Bool)
    (u : Room L q) (x : Site L) (B : Finset (Site L)) :
    event (P w b false) (P w b true) (fun ω => F ω b) u x B =
      if marks w x B = b then F (atSite u x) b else 0 := by
  have he : ((∀ v ∈ P w b false, locate x v ∈ B) ∧
    (∀ v ∈ P w b true, locate x v ∉ B)) ↔ marks w x B = b := by
    simp only [P,forall_mem_image,mem_filter,mem_univ,true_and,locate,marks,funext_iff]
    constructor
    · rintro ⟨ha,hb⟩ i
      cases he : b i
      · simp [ha he]
      simp [hb he]
    intro h
    constructor <;> intro i hi <;> simpa using (h i).trans hi
  simp only [event,Ledger.one,he,mul_ite,mul_zero,mul_one]

theorem positive (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hf : Local F) (hF : ∀ ω b, |F ω b| ≤ 1) (w : ι → Point) :
    converges (fun j => Labels.observe (side j) (res j) s h w F) := by
  let E := fun b : ι → Bool => fun j =>
    R (L:=side j) (q:=res j) s h (event (P w b false) (P w b true) (fun ω => F ω b))
  have ht : ∀ b, converges (E b) :=
    fun b => fixed_event hs hh _ _ (hf.comp (fun f => f b)) (fun _ => hF _ _)
  apply (converges.sum E ht).congr
  intro j
  unfold E Labels.observe
  rw [← R_sum]
  congr 1
  funext u x B
  simp [pattern]

end Dyson.Core.Located
