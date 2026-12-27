module
public import Dyson.Core.Arch.Mesh
public import Dyson.Core.Turns.Estimate

@[expose] public section
noncomputable section
namespace Dyson.Core.Offset
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Flight Real Sweeps Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]
variable {L n : ℕ} [NeZero L] {B C D : Finset α} {a b : Lift α} {z p y : ℝ}
variable {U W : Curve α} {A E : Aug α} {x : α → ZMod L} {F G : α → ℝ}

inductive Mix (x : α → ZMod L) (B : Finset α) : Finset α → Curve α → Aug α → Prop
| atom (a : Lift α) (ha : Compatible x a) : Mix x B (forward a B) (fun y => Network.wire y a) (raw a B)
| blend {C : Finset α} {U W : Curve α} {A E : Aug α} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : Mix x B C U A) (k : Mix x B C W E) :
    Mix x B C (fun y => Network.blend p (U y) (W y)) (Network.blend p A E)

theorem Mix.finish (h : Mix x B C U A) (ha : Compatible x a) :
    Mix x B (forward a C) (fun y => U y * Network.wire y a) (splice A (raw a C)) := by
  induction h with
  | atom b hb =>
    have hc : Compatible x (Dyson.Core.follow b a) := by
      intro i
      unfold Compatible at ha hb
      simp only [Dyson.Core.follow,Equiv.trans_apply,ha,hb,Int.cast_add,add_assoc]
    rw [← raw_splice,show forward a (forward b B) = forward (Dyson.Core.follow b a) B from
      by simp [forward,Dyson.Core.follow,Finset.image_image,Function.comp_def]]
    simp_rw [← wire_follow]
    exact .atom _ hc
  | @blend C U W A E p hp _ _ hf hg =>
    have he : splice (Network.blend p A E) (raw a C) = Network.blend p (splice A (raw a C)) (splice E (raw a C)) := by
      rw [splice_left,splice_left,splice_left]
      simp only [Network.blend,Matrix.add_mul,Matrix.smul_mul,smul_add,Matrix.sub_mul,sub_smul,one_smul]
      abel
    rw [he]
    simp only [Network.blend,Matrix.add_mul,Matrix.smul_mul]
    exact .blend hp hf hg

theorem Mix.seq (h : Mix x B C U A) (g : Mix x C D W E) :
    Mix x B D (fun y => U y * W y) (splice A E) := by
  induction g with
  | atom a ha => exact h.finish ha
  | @blend D V W P E p hp _ _ hf hg =>
    have he : splice A (Network.blend p P E) = Network.blend p (splice A P) (splice A E) := by
      rw [splice_right,splice_right,splice_right]
      simp only [Network.blend,Matrix.mul_add,Matrix.mul_smul,smul_add,Matrix.mul_sub,sub_smul,one_smul]
      abel
    rw [he]
    simp only [Network.blend,Matrix.mul_add,Matrix.mul_smul]
    exact .blend hp hf hg

variable {t : Trial (Site L) Ω} {u : Trial (Site L) Ψ} {a' : Experiment t} {b' : Experiment u}

def Valid (T : Tilt a') := ∀ B r,
  Mix (fun i => i 0) B (t.next B r) (T.fresh B r) (a'.fresh B r)

theorem Valid.join {T : Tilt a'} {S : Tilt b'} (h : Valid T) (g : Valid S) :
    Valid (T.join S) := fun B r => by
  rw [show (t.seq u).next B r = u.next (t.next B r.1) r.2 from Exposure.image_follow _ _ _]
  exact (h B r.1).seq (g _ r.2)

theorem wait_valid (L : ℕ) [NeZero L] : Valid (Tilt.wait (Site L)) := by
  intro B r
  rw [(Arc.start _).next]
  change Mix _ B (forward (idle _) B) (fun _ => 1) (raw (idle _) B)
  simpa only [wire_idle] using Mix.atom (x := fun i : Site L => i 0) (B := B)
    (idle _) (by intro i; simp [idle])

theorem gate_valid (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) :
    Valid (Tilt.gate hL e hp) := by
  intro B r
  rw [(coinGate hL e hp).next]
  change Mix _ B (forward (fire e r) B) (fun y => Tilt.burst e p B r y) (obscure e p B r)
  have ha := Mix.atom (x := fun i : Site L => i 0) (B := B) (idle _) (by intro i; simp [idle])
  have hb := Mix.atom (B := B) (bond e) (bond_compatible hL e)
  by_cases hd : Disjoint B {e.1,tip e}
  · rw [forward_hide e B hd] at hb
    simp only [wire_idle] at ha
    cases r <;> simp only [fire,Tilt.burst,obscure,hd,↓reduceIte,Bool.false_eq_true,
      forward_hide e B hd] <;> exact .blend hp ha hb
  cases r <;> simp only [Tilt.burst,obscure,hd,↓reduceIte,fire,Bool.false_eq_true]
  · exact ha
  exact hb

theorem run_valid (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (es : List (Edge L)) :
    Valid (Tilt.run hL hp es) := by
  induction es with
  | nil => exact wait_valid L
  | cons e es ih => exact (gate_valid hL hp e).join ih

theorem grid_valid (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Valid (Tilt.grid hL hp n) := by
  induction n with
  | zero => exact wait_valid L
  | succ n ih => exact ih.join (run_valid hL hp _)

end Dyson.Core.Offset
