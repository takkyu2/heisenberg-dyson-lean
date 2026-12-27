module
public import Dyson.Core.Pointed.Fields

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}

def tag (v : Point) (u : Pattern) : ℝ := if u.2 0 then (v 0:ℝ) else 0

theorem tag_eq (a : Root M) (y : M.Tape) : tag (a.D y) (stamp a) = a.dx y := by
  rw [Root.dx_eq]
  simp [tag,stamp,ite_not]

def applyStep (g : ℝ → ℝ) (A : Field) : Field := fun M a =>
  M.Fresh fun y => g (a.dx y)*A M (a.arrive y)

variable {g : ℝ → ℝ}
theorem local_step (H : Fine s φ) (hG : Cyl G) (hC : 0 < C) (hg : ∀ x, |g x| ≤ C) :
    Observable φ (applyStep g (fromPattern G)) := by
  let f (v : Point) (u : Pattern) := g (tag v u)*G (move v u)
  have he : applyStep g (fromPattern G) = (fun _ => expect f) := by
    funext M a
    unfold applyStep expect
    congr 1;funext y
    simp only [fromPattern,f,tag_eq,← stamp_shift,← Root.arrive_eq]
  obtain ⟨T,hT,hg'⟩ := hG.bdd
  rw [he]
  apply H.observable (C:=C*T) _ (by positivity)
  · intro v u
    unfold f;rw [abs_mul];exact mul_le_mul (hg _) (hg' _) (abs_nonneg _) hC.le
  intro v
  exact (mobile 0).pair (hG.shift v) (fun b x => g (if b then (v 0:ℝ) else 0)*x)

theorem apply_distance (_hC : 0 < C) (hg : ∀ x, |g x| ≤ C) (A B : Field) (M : Model) :
    dev (applyStep g A) (applyStep g B) M ≤ C*dev A B M := by
  unfold dev
  rw [← flow_end (M:=M) (fun a => |A M a - B M a|),flow_eq,← Avg.scale]
  refine M.pool.mono fun a => (M.Fresh.difference _ _).trans ?_
  rw [← Avg.scale]
  apply M.Fresh.mono
  intro y
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)

theorem Observable.apply (hA : Observable φ A) (H : Fine s φ) (hC : 0 < C) (hg : ∀ x, |g x| ≤ C) :
    Observable φ (applyStep g A) := by
  apply Observable.close
  intro ε he
  obtain ⟨G,hG,h⟩ := hA _ (div_pos he hC)
  refine ⟨_,local_step H hG hC hg,?_⟩
  filter_upwards [h] with M hm
  exact (apply_distance hC hg _ _ _).trans_lt ((lt_div_iff₀' hC).mp hm)

theorem Observable.next (hA : Observable φ A) (H : Fine s φ) :
    Observable φ (fun M => P (A M)) := by
  have he : applyStep (fun _ => 1) A = (fun M => P (A M)) := by
    funext M a; simp [applyStep,P]
  rw [← he]
  exact hA.apply H zero_lt_one (fun _ => by simp)

def motion (g : ℝ → ℝ) : Field := fun M a => M.Fresh (fun y => g (a.dx y))

theorem moving (H : Fine s φ) (hC : 0 < C) (hg : ∀ x, |g x| ≤ C) :
    Observable φ (motion g) := by
  have he : applyStep g (fromPattern (fun _ => 1)) = motion g := by
    funext M a; simp [applyStep,fromPattern,motion]
  rw [← he]
  exact local_step H (constant _) hC hg

theorem Observable.iter (hA : Observable φ A) (H : Fine s φ) (j : ℕ) :
    Observable φ (fun M => P^[j] (A M)) := by
  induction j with
  | zero => exact hA
  | succ j ih => simp only [iterate_succ_apply']; exact ih.next H

end Dyson.Core.Pointed
