module
public import Dyson.Core.Shelter.Form

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
variable {a' : Trial (Site L) Ω} {b' : Trial (Site L) Ψ}
variable {u' : Experiment a'} {w' : Experiment b'}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
open Arch

def Replay (T : Tilt u') (p : ℝ) (v : Ω → Strip L) :=
  ∀ B i (G : Site L → ℝ) (t : ℝ) F, send G t p F B (v i) =
    alter G t (T.fresh B (a'.view B i) t) *ᵥ F

theorem Replay.seq {T : Tilt u'} {U : Tilt w'} {v : Ω → Strip L} {w : Ψ → Strip L}
    (h : Replay T p v) (k : Replay U p w) (hv : Program p a' v) :
    Replay (T.join U) p (concat v w) := by
  intro B i G t F
  rw [concat,send_join,hv.last,h,k]
  simp only [Tilt.join,Tilt.both,Trial.seq,Trial.reveal,Trial.next_seen,alter_mul,mulVec_mulVec]

theorem replay_wait (L : ℕ) [NeZero L] (p : ℝ) :
    Replay (Tilt.wait (Site L)) p (fun _ => []) := by
  intro B i G t F
  have hi : alter G t (1 : M (Site L)) = 1 := by
    ext i j
    by_cases h : i=j <;> simp [alter,Matrix.one_apply,h]
  simp [send,Tilt.wait,hi]

theorem replay_gate (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) :
    Replay (Tilt.gate hL e hp) p (bitTape e) := by
  intro B i G t F
  change atGate G t p B (e,i) F =
    alter G t (Tilt.burst e p B (hide {e.1,tip e} B i) t) *ᵥ F
  rw [tilted_gate hL]
  by_cases hd : Disjoint B {e.1,tip e} <;> simp [Tilt.burst,hide,hd]

theorem replay_run (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    Replay (Tilt.run hL hp l) p (loop hp l) := by
  induction l with
  | nil => exact replay_wait _ _
  | cons e l ih =>
    rw [loop]
    exact (replay_gate hL hp e).seq ih (.switch e hp)

theorem replay_grid (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Replay (Tilt.grid hL hp n) p (tape L hp n) := by
  induction n with
  | zero => exact replay_wait _ _
  | succ n ih =>
    rw [tape]
    exact ih.seq (replay_run hL hp (sweep L)) (tape_ok L hp n).1

variable {U : Flight.Curve (Site L)} {P : Aug (Site L)} {X : Site L → ZMod L}
theorem support (h : Mix X B C U P) (t : ℝ) :
    (∀ i j, 0 ≤ U t i j) ∧ ∀ i j, i ∉ B → j ∈ C → U t i j = 0 := by
  induction h with
  | atom a ha =>
    constructor
    · intro i j; simp only [Network.wire,Matrix.of_apply];split <;> positivity
    intro i j hi hj
    have hh : a.perm i ≠ j := fun he => hi (mem_forward.mp (he.symm ▸ hj))
    simp [Network.wire,hh]
  | @blend C U W P Q p hp _ _ ih ik =>
    constructor
    · intro i j
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (ih.1 i j)) (mul_nonneg hp.1 (ik.1 i j))
    intro i j hi hj
    simp [Network.blend,ih.2 _ _ hi hj,ik.2 _ _ hi hj]

def remove (B : Finset (Site L)) (F : Site L → ℝ) : Site L → ℝ :=
  fun i => if i ∈ B then 0 else F i

theorem removed (h : Mix X B B U P) (F G : Site L → ℝ) (t z : ℝ) :
    F ⬝ᵥ (changeK B z G U t *ᵥ F) = z*(remove B F ⬝ᵥ (alter G t (U t) *ᵥ remove B F)) := by
  simp only [dotProduct,mulVec,changeK,alter,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    blind_left,remove,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i ∈ B
  · simp [hi]
  by_cases hj : j ∈ B
  · simp [hi,hj,(support h t).2 _ _ hi hj]
  simp only [hi,hj,↓reduceIte]
  ring

end Dyson.Core.Shelter
