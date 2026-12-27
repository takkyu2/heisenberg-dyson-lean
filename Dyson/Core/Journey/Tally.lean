module
public import Dyson.Core.Journey.Line

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}

def spatial (t : Fin 3) (f : Site L → ℝ) (e : Edge L) :=
  if e.2 = t then f e.1 else 0

def sample (i : Site L) (f : Site L → ℝ) : Point → ℝ := fun v => f (i+proj L v)

theorem shift_line (t : Fin 3) (V : Point → ℝ) (l : Strip L) (i : Site L) (v b : Point) :
    line t V (b+v) l i = line t (fun w => V (b+w)) v l i := by
  induction l generalizing i v with
  | nil => rfl
  | cons g l ih =>
    rw [line,line,add_assoc,ih]
    congr 1
    simp [mark,base,← apply_ite (b+·),add_sub_add_left_eq_sub]

theorem line_cons (hL : 3 ≤ L) (g : Edge L × Bool) (t : Fin 3) (f : Site L → ℝ)
    (i : Site L) (l : Strip L) :
    line t (sample i f) 0 (g::l) i =
    mark t (sample i f) 0 (addend g i) +
      line t (sample (Bridge.flip g i) f) 0 l (Bridge.flip g i) := by
  rw [line,zero_add]
  have he := shift_line t (sample i f) l (Bridge.flip g i) 0 (addend g i)
  rw [add_zero] at he
  rw [he]
  simp only [sample,map_add,← add_assoc,proj_addend hL];rfl

theorem mark_gate (hL : 3 ≤ L) (g : Edge L × Bool) (t : Fin 3) (f : Site L → ℝ)
    (i : Site L) :
    mark t (sample i f) 0 (addend g i) = spatial t f g.1 * fired g.2 *
      ((if i=g.1.1 then 1 else 0)-(if i=tip g.1 then 1 else 0)) := by
  rcases g with ⟨e,_|_⟩
  · simp [fired,addend]
  have he := endpoints hL e
  by_cases hi : i=e.1
  · subst i
    by_cases h : e.2=t
    · subst t; simp [addend,he,fired,mark,base,spatial,sample,axisVec]
    simp [addend,he,fired,mark,spatial,axisVec,h,Ne.symm h]
  by_cases hj : i=tip e
  · subst i
    by_cases h : e.2=t
    · subst t
      have ht : base e.2 0 (-axisVec e) = -axisVec e := by simp [base,axisVec]
      have hq : tip e + proj L (-axisVec e) = e.1 := by
        rw [map_neg,proj_axis,tip];abel
      rw [map_neg] at hq
      have hu : axisVec e e.2 = 1 := by simp [axisVec]
      simp [addend,hi,fired,mark,ht,spatial,sample,hq,hu]
    simp [addend,hi,fired,mark,spatial,axisVec,h,Ne.symm h]
  simp [addend,hi,hj]

theorem line_net (hL : 3 ≤ L) (t : Fin 3) (f : Site L → ℝ) (B : Finset (Site L)) (l : Strip L) :
    ∑ i, free B i * line t (sample i f) 0 l i = integral (spatial t f) B l := by
  induction l generalizing B with
  | nil => simp [line,integral]
  | cons g l ih =>
    simp only [line_cons hL,mul_add,Finset.sum_add_distrib,integral]
    congr 1
    · simp only [mark_gate hL,← mul_assoc,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true,Shelter.net]
      ring
    have ht (i : Site L) : free B i = free (advance B g) (Bridge.flip g i) := by
      simp only [Shelter.free,Shelter.adv]
    simp only [ht]
    exact (Equiv.sum_comp (Bridge.flip g) (fun i =>
      free (advance B g) i * line t (sample i f) 0 l i)).trans (ih _)

end Dyson.Core.Journey
