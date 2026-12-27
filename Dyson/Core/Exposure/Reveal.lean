module
public import Dyson.Core.Exposure.Deselect
public import Dyson.Core.Propagation

/-! Sum over all candidate sets but let exactly one contribute. The
conditional network on holes is the original prior on fresh gates
multiplied by one no-circuit indicator. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane
open scoped Classical

variable {D I Ω : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype Ω]

def selection (a : Board (D ⊕ I)) (B : Finset (D ⊕ I)) :=
  if Candidate a (ports D I) B then Frozen a B else 0

theorem selection_nonneg (a : Board (D ⊕ I)) (B : Finset (D ⊕ I)) : 0 ≤ selection a B := by
  unfold selection; split
  · exact Frozen_nonneg _ _
  · exact le_rfl

theorem Seen.selection_eq {a b : Board (D ⊕ I)} {B : Finset (D ⊕ I)} (h : Seen B a b) :
    selection a B = selection b B := by simp only [selection,h.candidate,h.frozen]

theorem deselect (a : Board (D ⊕ I)) (B : Finset (D ⊕ I)) :
    selection a B * clearCut (arrow a * arrow (stop B)) =
      if captured a (ports D I) = B then factor a.2 (ports D I ∪ a.1) else 0 := by
  by_cases he : captured a (ports D I) = B
  · subst B
    simp [selection,candidate_captured,complete_indicator (candidate_captured _ _), frozen_factor]
  · by_cases hc : Candidate a (ports D I) B
    · simp [complete_indicator hc,he]
    · simp [selection,hc,he]

namespace Trial

variable (a : Trial (D ⊕ I) Ω)

def exposed (r : Ω) := captured (a.wire r) (ports D I)

def mult (r : Ω) := a.wt r * factor (a.wire r).2 (ports D I ∪ (a.wire r).1)

def holes (B : Finset (D ⊕ I)) (r : Ω) :=
  (a.fresh B r).seq (.deterministic (arrow (stop B)) (arrow_routing _))

def observe (f : Finset (D ⊕ I) → Ω → M (D ⊕ I) → ℝ) :=
  ∑ r, a.mult r *
    f (a.exposed r) (a.view (a.exposed r) r) (arrow (discard (a.wire r) (a.exposed r)))

def conditionalSum (f : Finset (D ⊕ I) → Ω → M (D ⊕ I) → ℝ)
    (B : Finset (D ⊕ I)) (r : Ω) : ℝ :=
  (a.holes B r).average (fun X => clearCut X * f B r X)

theorem select_terms (r : Ω) (f : Finset (D ⊕ I) → Ω → M (D ⊕ I) → ℝ) :
    (∑ B, selection (a.wire (a.view B r)) B *
        (clearCut (arrow (a.wire r) * arrow (stop B)) *
          f B (a.view B r) (arrow (a.wire r) * arrow (stop B)))) =
      factor (a.wire r).2 (ports D I ∪ (a.wire r).1) *
        f (a.exposed r) (a.view (a.exposed r) r) (arrow (discard (a.wire r) (a.exposed r))) := by
  have he (B) := (a.seen B r).selection_eq.symm
  simp only [he,← mul_assoc,deselect,ite_mul,zero_mul,Fintype.sum_ite_eq]
  rw [discard_arrow,exposed]

theorem reveal_formula (f : Finset (D ⊕ I) → Ω → M (D ⊕ I) → ℝ) :
    a.observe f =
      ∑ B, ∑ r, a.wt r * (selection (a.wire (a.view B r)) B *
        a.conditionalSum f B (a.view B r)) := by
  simp only [observe,mult,mul_assoc,← select_terms]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun B _ => ?_
  let g := fun r (X : M (D ⊕ I)) =>
    selection (a.wire r) B * (clearCut (X * arrow (stop B)) * f B r (X * arrow (stop B)))
  refine (a.integrate B g).trans ?_
  refine sum_congr rfl fun r _ => ?_
  dsimp only [g]
  rw [(a.fresh B (a.view B r)).prior.scale _ (fun X =>
    clearCut (X * arrow (stop B)) * f B (a.view B r) (X * arrow (stop B)))]
  rfl

theorem compare {f g : Finset (D ⊕ I) → Ω → M (D ⊕ I) → ℝ}
    (h : ∀ B r, Candidate (a.wire r) (ports D I) B →
      a.conditionalSum f B r ≤ a.conditionalSum g B r) :
    a.observe f ≤ a.observe g := by
  rw [reveal_formula,reveal_formula]
  refine sum_le_sum fun B _ => sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left ?_ (a.pos _)
  unfold selection
  split
  next he => exact mul_le_mul_of_nonneg_left (h _ _ he) (Frozen_nonneg _ _)
  next => simp

theorem compare_first (i j : I) (g : Finset (D ⊕ I) → Ω → ℝ)
    (h : ∀ B r, Candidate (a.wire r) (ports D I) B →
      0 < success (a.holes B r) ∧ conditioned (a.holes B r) (fun X => first X i j) ≤ g B r) :
    (∑ r, a.mult r * first (arrow (discard (a.wire r) (a.exposed r))) i j) ≤
      ∑ r, a.mult r * g (a.exposed r) (a.view (a.exposed r) r) := by
  refine a.compare (f := fun _ _ X => first X i j) (g := fun B r _ => g B r) ?_
  intro B r hc
  obtain ⟨hs,hg⟩ := h B r hc
  rw [conditioned,div_le_iff₀ hs] at hg
  change _ ≤ (a.holes B r).average (fun X => clearCut X * g B r)
  simp only [mul_comm _ (g B r),(a.holes B r).prior.scale]
  exact hg

end Trial
end Dyson.Core.Exposure
