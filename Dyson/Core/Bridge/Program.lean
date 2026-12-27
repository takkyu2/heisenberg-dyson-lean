module
public import Dyson.Core.Bridge.Local

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

abbrev Strip (L : ℕ) := List (Edge L × Bool)

inductive Program (p : ℝ) :
    {Ω : Type} → [Fintype Ω] → Trial (Site L) Ω → (Ω → Strip L) → Prop
  | empty : Program p (sealPins (∅ : Finset (Site L))) (fun _ => [])
  | switch (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
      Program p (Trial.swap e.1 (tip e) hp) (bitTape e)
  | seq {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ] {a : Trial (Site L) Ω} {b : Trial (Site L) Ψ}
      {t : Ω → Strip L} {w : Ψ → Strip L} :
      Program p a t → Program p b w → Program p (a.seq b) (concat t w)

variable {a : Trial (Site L) Ω} {t : Ω → Strip L} {l u : Strip L}

def edges (l : Strip L) := l.map Prod.fst

theorem Program.shape (h : Program p a t) : Shape t := by
  induction h with
  | empty => exact fun _ _ => rfl
  | switch => exact fun _ _ => rfl
  | seq _ _ h k => intro r s; simp only [concat,List.map_append,h r.1 s.1,k r.2 s.2]

theorem Program.pure (h : Program p a t) : Pure a := by
  induction h with
  | empty => exact fun _ => rfl
  | switch => rintro (_|_) <;> rfl
  | seq _ _ h k =>
    intro r
    simp [Trial.seq,Trial.compose,Exposure.follow,h _,k _]

def flip (g : Edge L × Bool) : Equiv.Perm (Site L) :=
  if g.2 then Equiv.swap g.1.1 (tip g.1) else 1

def advance (B : Finset (Site L)) (g : Edge L × Bool) := B.image (flip g)

def stopAt (B : Finset (Site L)) (l : Strip L) := l.foldl advance B

def act (p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool) :=
  pick p g.1.1 (tip g.1) B g.2

def carry (p : ℝ) (B : Finset (Site L)) : Strip L → M (Site L)
  | [] => 1
  | g::l => act p B g * carry p (advance B g) l

theorem carry_append (p : ℝ) (B : Finset (Site L)) (l u : Strip L) :
    carry p B (l++u) = carry p B l * carry p (stopAt B l) u := by
  induction l generalizing B with
  | nil => simp [carry,stopAt]
  | cons g l ih => simp [carry,ih,stopAt,mul_assoc]

theorem next_switch (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) (r : Bool) (B : Finset (Site L)) :
    (Trial.swap e.1 (tip e) hp).next B r = advance B (e,r) := by
  cases r <;> rfl

theorem Program.last (h : Program p a t) (B : Finset (Site L)) (r : Ω) :
    stopAt B (t r) = a.next B r := by
  induction h generalizing B with
  | empty => simp [stopAt,sealPins,Trial.next,Exposure.image,stop]
  | switch e hp => exact (next_switch hp e r B).symm
  | @seq Ω Ψ _ _ a b t w _ _ h k =>
    rw [concat,stopAt,List.foldl_append]
    change stopAt (stopAt B (t r.1)) (w r.2) = _
    rw [h,k]
    simp only [Trial.seq,Trial.next,Trial.compose,image_follow]

theorem Program.reveal (h : Program p a t) (B : Finset (Site L)) (r : Ω) :
    fieldKernel a r B = carry p B (t r) := by
  induction h generalizing B with
  | empty =>
    change arrow (stop ∅) = 1
    ext; simp [arrow,stop,clear,Matrix.one_apply]
  | switch e hp =>
    rw [fieldKernel,pick_eq,(pick_env hp _ _).viewed,bitTape,carry,carry,mul_one]; rfl
  | @seq Ω Ψ _ _ a b t w ht _ h k =>
    rw [concat,carry_append,ht.last,← h,← k]
    simp only [fieldKernel,Trial.seq,Trial.reveal,Trial.renew,a.next_seen,Layer.seq]

open Dilute

def rounds (L : ℕ) [NeZero L] : ℕ → List (Edge L)
  | 0 => []
  | n+1 => rounds L n ++ sweep L

theorem round_add (L : ℕ) [NeZero L] (n m : ℕ) :
    rounds L (n+m) = rounds L n ++ rounds L m := by
  induction m with
  | zero => simp [rounds]
  | succ m ih => rw [← Nat.add_assoc,rounds,ih,rounds,List.append_assoc]

theorem batch_program (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    ∃ t, Program p (Batch.run hp l).trial t ∧ ∀ r, edges (t r) = l := by
  induction l with
  | nil => exact ⟨_,.empty,fun _ => rfl⟩
  | cons e l ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨_,(.seq (.switch e hp) ht),?_⟩
    rintro ⟨r,s⟩
    exact congrArg (e :: ·) (he s)

theorem many_program (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ∃ t, Program p (many L hp n).trial t ∧ ∀ r, edges (t r) = rounds L n := by
  induction n with
  | zero => exact ⟨_,.empty,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    obtain ⟨w,hw,hf⟩ := batch_program hp (sweep L)
    refine ⟨_,ht.seq hw,?_⟩
    rintro ⟨r,s⟩
    simpa only [concat,edges,List.map_append,rounds] using congrArg₂ (·++·) (he r) (hf s)

theorem split_rounds {n : ℕ} (h : edges l = rounds L (n+1)) :
    ∃ t u, l = t ++ u ∧ edges t = rounds L n ∧ edges u = sweep L := by
  rw [rounds,edges] at h
  obtain ⟨t,u,h1,h2,h3⟩ := List.map_eq_append_iff.mp h
  exact ⟨t,u,h1,h2,h3⟩

theorem deg_rounds (x : Site L) (n : ℕ) : degree (rounds L n) x = 6*n := by
  induction n with
  | zero => simp [degree,rounds]
  | succ n ih =>
    rw [rounds,show ∀ a b, degree (a++b) x = degree a x + degree b x from
      fun _ _ => by simp [degree],degree_six,ih]
    push_cast; ring

theorem traffic_rounds (L : ℕ) [NeZero L] (hp : 0 ≤ p) (h : 120*p ≤ 1) (n : ℕ) :
    Cap (traffic (rounds L n) p) (Real.exp (120*p*n)) := by
  induction n with
  | zero => simp only [rounds,traffic,List.map_nil,List.prod_nil,Nat.cast_zero,mul_zero,Real.exp_zero]
            exact Cap.one _
  | succ n ih =>
    rw [rounds,show ∀ a b, traffic (a++b) p = traffic a p * traffic b p from
      fun _ _ => by simp [traffic],Nat.cast_succ,mul_add,mul_one,Real.exp_add]
    exact ih.mul (traffic_cap L hp h) (Real.exp_pos _).le (Real.exp_pos _).le

end Dyson.Core.Bridge
