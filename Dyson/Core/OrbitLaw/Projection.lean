module
public import Dyson.Core.OrbitLaw.Return

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

theorem code_move (v : Point) (u : Room L q) :
    shift v (code u) =
    code (u.1,pull (located (moveBy (proj L v))) u.2) := by
  funext i
  rw [Bool.eq_iff_iff,shift,Process.code,Process.code,decide_eq_true_eq,decide_eq_true_eq,
    combine_pull,pull_mem]
  simp [spot,located,moveBy]

theorem periodic (u : Room L q) (he : proj L v = proj L w) :
    shift v (code u) = shift w (code u) := by rw [code_move,code_move w,he]

def approximation (n : ℕ) (u : Room L q) (x : Site L) :=
  proj L (probe n (code u) (Geometry.point x))

theorem projects (u : Room L q) (n : ℕ) (v : Point) :
    approximation n u (proj L v) = proj L (probe n (code u) v) := by
  have he (w : Point) : probe n (code u) w = w + probe n (shift w (code u)) 0 := by
    simpa using probe_shift w 0 n (code u)
  rw [approximation,he,he v,map_add,map_add,Geometry.proj_point,periodic u (Geometry.proj_point _)]

theorem probes (u : Room L q) (n : ℕ) (v : Point) (i : ℕ) :
    (approximation n u)^[i] (proj L v) = proj L ((probe n (code u))^[i] v) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',ih,projects]

theorem near_iter (ω : Ω) (n i : ℕ) (v : Point) :
    near v ((probe n ω)^[i] v) (i*(n+1)) := by
  induction i with
  | zero => exact near_self _ _
  | succ i ih =>
    rw [iterate_succ_apply',Nat.succ_mul]
    exact ih.trans (scout_short _ _ _)

theorem flag_lift (hl : r*(n+1) < L) (u : Room L q) (v : Point) :
    flag r (approximation n u) (proj L v) = flag r (probe n (code u)) v := by
  apply congrArg Ledger.one
  apply propext
  refine Far.congr fun i => ?_
  rw [probes]
  refine ⟨lift_square (near_iter _ _ _ _) (near_self v 0) ?_,congrArg _⟩
  rw [add_zero]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ i.isLt.le) hl

theorem flag_shift (n r : ℕ) (ω : Ω) (v : Point) :
    flag r (probe n ω) v = flag r (probe n (shift v ω)) 0 := by
  have ht (i : ℕ) : (probe n ω)^[i] v = v + (probe n (shift v ω))^[i] 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih,probe_shift]
  apply congrArg Ledger.one
  apply propext
  exact Far.congr fun i => by rw [ht,add_eq_left]

theorem contract [NeZero q] (hs : 0 ≤ s) (h : ℝ) (hl : r*(n+1) < L) (x : Site L) :
    clock s h (fun u : Room L q => flag r (approximation n u) x) =
    clock s h (fun u : Room L q => flag r (probe n (code u)) 0) := by
  let v := Geometry.point x
  let F := fun y : Scenario L q => flag r (probe n (code (1,y))) 0
  refine Eq.trans ?_ (translation hs h (proj L v) F)
  unfold observe
  congr 1
  funext u
  rw [← show proj L v = x from Geometry.proj_point _,flag_lift hl,flag_shift,code_move]
  rfl

theorem accuracy_site [NeZero q] (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (x : Site L) :
    clock s h (fun u : Room L q => Ledger.one (u.1 x ≠ approximation n u x)) ≤ err s (n+1) := by
  have ht := accuracy (L:=L) hs hh hq (Geometry.point x)
  unfold miss at ht
  simp only [Geometry.proj_point] at ht
  exact ht

end Dyson.Core.OrbitLaw
