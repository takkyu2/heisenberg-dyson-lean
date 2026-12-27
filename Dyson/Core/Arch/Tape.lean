module
public import Dyson.Core.Arch.Broad

@[expose] public section
noncomputable section
namespace Dyson.Core.Arch
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L : ℕ} [NeZero L] {d n m j k N : ℕ}
variable {B : Finset (Site L)} {x y : Site L} {p b s z ρ δ : ℝ} {l u : Strip L}
variable {F G H : Ticket L} {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω}
variable {t w : Ω → Strip L} {A : Finset (Site L) → Prop}
attribute [local irreducible] book choices
set_option exponentiation.threshold 600


open Dilute Sweeps
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {U : ℕ}

def loop (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (es : List (Edge L)) → (Batch.run hp es).Ω → Strip L
  | [] => fun _ => []
  | e::es => concat (bitTape e) (loop hp es)

def tape (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (n : ℕ) → (many L hp n).Ω → Strip L
  | 0 => fun _ => []
  | n+1 => concat (tape L hp n) (loop hp (sweep L))

theorem loop_ok (hp : p ∈ Set.Icc (0:ℝ) 1) (es : List (Edge L)) :
    Program p (Batch.run hp es).trial (loop hp es) ∧ ∀ i, edges (loop hp es i) = es := by
  induction es with
  | nil => exact ⟨.empty,fun _ => rfl⟩
  | cons e es ih =>
    rw [loop]
    exact ⟨(.seq (.switch e hp) ih.1),fun i => congrArg (e :: ·) (ih.2 i.2)⟩

theorem tape_ok (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Program p (many L hp n).trial (tape L hp n) ∧ ∀ i, edges (tape L hp n i) = rounds L n := by
  induction n with
  | zero => exact ⟨.empty,fun _ => rfl⟩
  | succ n ih =>
    rw [tape]
    refine ⟨ih.1.seq (loop_ok hp (sweep L)).1,fun i => ?_⟩
    change edges (tape L hp n i.1 ++ loop hp (sweep L) i.2) = _
    rw [show ∀ l u : Strip L, edges (l++u) = edges l ++ edges u from fun _ _ => List.map_append,
      ih.2]
    exact congrArg (rounds L n ++ ·) ((loop_ok hp (sweep L)).2 i.2)

theorem early (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n) :
    ∃ t w : (many L hp n).Ω → Strip L,
      (∀ i, tape L hp n i = t i ++ w i) ∧ (∀ i, edges (t i) = rounds L k) ∧
      ∀ d x, Cost (many L hp n).trial (tape L hp n) (zone d x)
        (fun i => noise x (t i)) (24*p*k) := by
  induction n,hk using Nat.le_induction with
  | base =>
    exact ⟨tape L hp k,fun _ => [],fun _ => (List.append_nil _).symm,
      (tape_ok L hp _).2,(tape_ok L hp _).1.noise (tape_ok L hp _).2⟩
  | succ n hn ih =>
    obtain ⟨t,w,ht,he,hc⟩ := ih
    refine ⟨fun i => t i.1,concat w (loop hp (sweep L)),fun i => ?_,fun i => he i.1,fun d x => ?_⟩
    · rw [tape]
      change tape L hp n i.1 ++ loop hp (sweep L) i.2 = t i.1 ++ (w i.1 ++ loop hp (sweep L) i.2)
      rw [ht,List.append_assoc]
    rw [tape]
    exact (hc d x).before (tape_ok L hp n).1.shape _ (loop hp (sweep L))

end Dyson.Core.Arch
