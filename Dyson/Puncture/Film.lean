module
public import Dyson.Puncture.Skip

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {a b z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

variable {l : Film L}

def raise (D : Finset (Site L)) (u : Track L) : Track L :=
  { u with state := fun t => u.state t ∪ D }

structure Safe (D : Finset (Site L)) (p : ℝ) (f : Scene L) : Prop where
  transit : ∀ B, Transition p f.loss (B ∪ D) (f.advance B ∪ D) (f.kernel B)
  amp : ∀ B, Amplify (f.kernel B) f.high

theorem safe_valid (B : Finset (Site L)) (h : ∀ s ∈ l, Safe D p s) :
    (raise D (timeline B l)).Valid p l.length := by
  induction l generalizing B with
  | nil => intro t ht; simp at ht
  | cons s l ih =>
    intro t ht
    cases t with
    | zero =>
      change Transition p s.loss (B ∪ D) ((timeline (s.advance B) l).state 0 ∪ D) (s.kernel B)
      rw [start]
      exact (h s (List.mem_cons_self ..)).transit _
    | succ t =>
      exact ih (s.advance B) (fun j hj => h j (List.mem_cons_of_mem _ hj)) t
        (Nat.le_of_succ_le_succ ht)

theorem safe_amp (B : Finset (Site L)) (h : ∀ s ∈ l, Safe D p s) :
    Amplify (cross B l) (boost l) := by
  induction l generalizing B with
  | nil => exact Amplify.one _
  | cons s l ih =>
    simp only [cross,boost,List.map_cons,List.prod_cons]
    exact ((h s (List.mem_cons_self ..)).amp B).mul
      (ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem safe_split (h : ∀ s ∈ l, Safe D p s) (t : ℕ) :
    Below (boost (l.take t)) (boost l) ∧ Below (boost (l.drop t)) (boost l) := by
  have ha := (safe_amp (L := L) (l := l.take t) (p := p) (D := D) ∅
    (fun s hs => h s (List.mem_of_mem_take hs))).major
  have hb := (safe_amp (L := L) (l := l.drop t) (p := p) (D := D) ∅
    (fun s hs => h s (List.mem_of_mem_drop hs))).major
  have he : boost (l.take t) * boost (l.drop t) = boost l := by
    rw [← boost_append,List.take_append_drop]
  exact ⟨by simpa only [he,mul_one] using (Below.refl ha.top).mul hb,
    by simpa only [he,one_mul] using ha.mul (Below.refl hb.top)⟩

theorem safe_left (B : Finset (Site L)) (h : ∀ s ∈ l, Safe D p s)
    {t : ℕ} (ht : t ≤ l.length) (x : Site L) (r : ℕ) :
    2^r * leak ((timeline B l).spread x t) x r ≤ ∑ j, boost l x j := by
  rw [Track.spread,clock_pipe B _ _ ht]
  refine (safe_amp B (p := p) (D := D) (l := l.take t)
    (fun s hs => h s (List.mem_of_mem_take hs))).escape x r |>.trans ?_
  exact sum_le_sum fun j _ => ((safe_split h t).1 x j).2

theorem safe_right (B : Finset (Site L)) (h : ∀ s ∈ l, Safe D p s)
    {t : ℕ} (ht : t ≤ l.length) (x : Site L) (r : ℕ) :
    2^r * leak (((timeline B l).back l.length).spread x t) x r ≤ ∑ j, boost l j x := by
  rw [Track.spread,Track.turn (ht := show 0+t ≤ l.length by omega),tsub_zero,clock_cut _ _ _ _ (by omega)]
  have he : (l.drop (l.length-t)).take t = l.drop (l.length-t) :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [he]
  refine ((safe_amp _ (p := p) (D := D) (l := l.drop (l.length-t))
    (fun s hs => h s (List.mem_of_mem_drop hs))).transpose.escape x r).trans ?_
  exact sum_le_sum fun j _ => ((safe_split h (l.length-t)).2 j x).2

end Dyson.Puncture
