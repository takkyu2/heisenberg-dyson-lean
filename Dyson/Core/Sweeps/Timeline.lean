module
public import Dyson.Core.Sweeps.Batch

/-! Joining complete sweeps at the level of a sample path. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure Pass Ports Dyson.Core.Geometry

structure Scene (L : ℕ) where
  advance : Finset (Site L) → Finset (Site L)
  kernel : Finset (Site L) → M (Site L)
  loss : ℝ
  high : M (Site L)

abbrev Film (L : ℕ) := List (Scene L)

variable {L : ℕ} [NeZero L] {p : ℝ} {B : Finset (Site L)} {l u : Film L}

structure Scene.Valid (p : ℝ) (s : Scene L) : Prop where
  transit : ∀ B, Transition p s.loss B (s.advance B) (s.kernel B)
  amp : ∀ B, Amplify (s.kernel B) s.high

def arrive (B : Finset (Site L)) (l : Film L) :=
  l.foldl (fun C s => s.advance C) B

def cross : Finset (Site L) → Film L → M (Site L)
  | _, [] => 1
  | B, s::l => s.kernel B * cross (s.advance B) l

def expense (l : Film L) := (l.map Scene.loss).sum

def boost (l : Film L) := (l.map Scene.high).prod

def timeline : Finset (Site L) → Film L → Track L
  | B, [] => ⟨fun _ => B,fun _ => 1,fun _ => 0⟩
  | B, s::l =>
    let a := timeline (s.advance B) l
    ⟨fun t => Nat.casesOn t B a.state, fun t => Nat.casesOn t (s.kernel B) a.kernel, fun t => Nat.casesOn t s.loss a.debit⟩

omit [NeZero L] in
theorem arrive_append (B : Finset (Site L)) (l u : Film L) :
    arrive B (l++u) = arrive (arrive B l) u := List.foldl_append

theorem cross_append (B : Finset (Site L)) (l u : Film L) :
    cross B (l++u) = cross B l * cross (arrive B l) u := by
  induction l generalizing B with
  | nil => simp [arrive,cross]
  | cons s l ih => simp [cross,ih,arrive,Matrix.mul_assoc]

omit [NeZero L] in
@[simp] theorem expense_append (l u : Film L) :
    expense (l++u) = expense l + expense u := by simp [expense]

@[simp] theorem boost_append (l u : Film L) :
    boost (l++u) = boost l * boost u := by simp [boost]

omit [NeZero L] in
@[simp] theorem start (B : Finset (Site L)) (l : Film L) : (timeline B l).state 0 = B := by
  cases l <;> rfl

omit [NeZero L] in
theorem clock_state (B : Finset (Site L)) (l : Film L) (t : ℕ) :
    (timeline B l).state t = arrive B (l.take t) := by
  induction l generalizing B t with
  | nil => simp [timeline,arrive]
  | cons s l ih =>
    cases t with
    | zero => rw [start]; rfl
    | succ t => exact ih (s.advance B) t

theorem clock_shift (B : Finset (Site L)) (s : Scene L) (l : Film L) (n : ℕ) :
    (timeline B (s::l)).pipe 1 n = (timeline (s.advance B) l).pipe 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Track.pipe,Track.pipe,ih,zero_add,show 1+n=n+1 by omega]
    rfl

theorem clock_pipe (B : Finset (Site L)) (l : Film L) (t : ℕ) (ht : t ≤ l.length) :
    (timeline B l).pipe 0 t = cross B (l.take t) := by
  induction l generalizing B t with
  | nil => simp only [List.length_nil,Nat.le_zero] at ht; subst t; rfl
  | cons s l ih =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [Track.pipe_front,clock_shift,ih _ _ (Nat.le_of_succ_le_succ ht),List.take_succ_cons,cross]
      rfl

omit [NeZero L] in
theorem clock_loss (B : Finset (Site L)) (l : Film L) :
    (timeline B l).loss l.length = expense l := by
  induction l generalizing B with
  | nil => simp [Track.loss,expense]
  | cons s l ih =>
    rw [Track.loss,List.length_cons,Finset.sum_range_succ']
    change _ + s.loss = _
    rw [add_comm]
    exact congrArg (s.loss + ·) (ih (s.advance B))

theorem clock_valid (B : Finset (Site L)) (h : ∀ s ∈ l, Scene.Valid p s) :
    (timeline B l).Valid p l.length := by
  induction l generalizing B with
  | nil => intro t ht; simp at ht
  | cons s l ih =>
    intro t ht
    cases t with
    | zero =>
      change Transition p s.loss B ((timeline (s.advance B) l).state 0) (s.kernel B)
      rw [start]
      exact (h s (List.mem_cons_self ..)).transit _
    | succ t =>
      exact ih (s.advance B) (fun j hj => h j (List.mem_cons_of_mem _ hj)) t
        (Nat.le_of_succ_le_succ ht)

theorem clock_amp (B : Finset (Site L)) (h : ∀ s ∈ l, Scene.Valid p s) :
    Amplify (cross B l) (boost l) := by
  induction l generalizing B with
  | nil => exact Amplify.one _
  | cons s l ih =>
    simp only [cross,boost,List.map_cons,List.prod_cons]
    exact ((h s (List.mem_cons_self ..)).amp B).mul
      (ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem clock_all (B : Finset (Site L)) (l : Film L) :
    (timeline B l).pipe 0 l.length = cross B l := by rw [clock_pipe B _ _ le_rfl,List.take_length]

theorem clock_cut (B : Finset (Site L)) (l : Film L) (t n : ℕ) (ht : t+n ≤ l.length) :
    (timeline B l).pipe t n = cross (arrive B (l.take t)) ((l.drop t).take n) := by
  induction l generalizing B t with
  | nil =>
    have he : n = 0 := by simp at ht; omega
    subst n; rfl
  | cons s l ih =>
    cases t with
    | zero => rw [clock_pipe _ _ _ (by omega),List.drop_zero]; rfl
    | succ t =>
      rw [List.drop_succ_cons,List.take_succ_cons]
      have he : (timeline B (s::l)).pipe (t+1) n =
          (timeline (s.advance B) l).pipe t n := by
        clear ih ht
        induction n with
        | zero => rfl
        | succ k hk =>
          rw [Track.pipe,Track.pipe,hk,show t+1+k=t+k+1 by omega]
          rfl
      rw [he,ih _ _ (by simp at ht; omega)]
      rfl

theorem clock_split (h : ∀ s ∈ l, Scene.Valid p s) (t : ℕ) :
    Below (boost (l.take t)) (boost l) ∧ Below (boost (l.drop t)) (boost l) := by
  have ha := (clock_amp (L := L) (l := l.take t) (p := p) ∅
    (fun s hs => h s (List.mem_of_mem_take hs))).major
  have hb := (clock_amp (L := L) (l := l.drop t) (p := p) ∅
    (fun s hs => h s (List.mem_of_mem_drop hs))).major
  have he : boost (l.take t) * boost (l.drop t) = boost l := by
    rw [← boost_append,List.take_append_drop]
  exact ⟨by simpa only [he,mul_one] using (Below.refl ha.top).mul hb,
    by simpa only [he,one_mul] using ha.mul (Below.refl hb.top)⟩

theorem clock_left (B : Finset (Site L)) (h : ∀ s ∈ l, Scene.Valid p s)
    {t : ℕ} (ht : t ≤ l.length) (x : Site L) (r : ℕ) :
    2^r * leak ((timeline B l).spread x t) x r ≤ ∑ j, boost l x j := by
  rw [Track.spread,clock_pipe B _ _ ht]
  refine (clock_amp B (p := p) (l := l.take t)
    (fun s hs => h s (List.mem_of_mem_take hs))).escape x r |>.trans ?_
  exact sum_le_sum fun j _ => ((clock_split h t).1 x j).2

theorem clock_right (B : Finset (Site L)) (h : ∀ s ∈ l, Scene.Valid p s)
    {t : ℕ} (ht : t ≤ l.length) (x : Site L) (r : ℕ) :
    2^r * leak (((timeline B l).back l.length).spread x t) x r ≤ ∑ j, boost l j x := by
  rw [Track.spread,Track.turn (ht := show 0+t ≤ l.length by omega),tsub_zero,clock_cut _ _ _ _ (by omega)]
  have he : (l.drop (l.length-t)).take t = l.drop (l.length-t) :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [he]
  refine ((clock_amp _ (p := p) (l := l.drop (l.length-t))
    (fun s hs => h s (List.mem_of_mem_drop hs))).transpose.escape x r).trans ?_
  exact sum_le_sum fun j _ => ((clock_split h (l.length-t)).2 j x).2

end Dyson.Core.Sweeps
