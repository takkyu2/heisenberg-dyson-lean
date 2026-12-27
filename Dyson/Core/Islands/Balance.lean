module
public import Dyson.Core.Islands.Minimum

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}

theorem carry_over (h : Walk (opp (mask a (wall m k))) 0 v)
    (hu : Walk (opp (mask (a.shift v) (wall m k))) 0 u) :
    Walk (opp (mask a (wall m k))) 0 (v+u) := by
  have ht := travel hu v
  rw [add_zero] at ht
  exact h.trans (ht.mono fun z e => by
    simpa [opp,mask,Root.shift_shift,sub_eq_add_neg,add_left_comm,add_comm] using e)

theorem carry_back (h : Walk (opp (mask a (wall m k))) 0 v) :
    Walk (opp (mask (a.shift v) (wall m k))) 0 (-v) := by
  have ht := travel h.back (-v)
  rw [neg_add_cancel,add_zero] at ht
  exact ht.mono fun z e => by
    simpa only [opp,mask,Root.shift_shift,sub_neg_eq_add,add_comm] using e

theorem balance (ha : Well m k a) (t : Fin 3) (h : Walk (opp (mask a (wall m k))) 0 v) :
    (v t:ℝ) + offset m k t M (a.shift v) = offset m k t M a := by
  have hb : Well m k (a.shift v) := ha
  obtain ⟨j,_,hj⟩ := covered ha
  obtain ⟨j',_,hj'⟩ := covered hb
  have hr := carry_back h
  obtain ⟨x,hx,he,hm⟩ := bottom_spec t (room hj) h.first
  obtain ⟨y,hy,hf,hn⟩ := bottom_spec t (room hj') hr.first
  have h₁ := hm _ (carry_over h hy)
  have ht := carry_over (u:=x) hr
  rw [Root.shift_shift,add_neg_cancel,Root.shift_zero] at ht
  have h₂ := hn _ (ht hx)
  simp only [Pi.add_apply,Pi.neg_apply] at h₁ h₂
  unfold offset
  rw [← he,← hf]
  exact_mod_cast (show v t + y t = x t by omega)

def free (a : Root M) : ℝ := if a.i ∈ a.B then 0 else 1

def displacement (t : Fin 3) (e : Step M) := free e.1 * (hop e t:ℝ)

def gauge (m k : ℕ) (t : Fin 3) (a : Root M) :=
  Extension.cut m k (fun a => free a * offset m k t M a) a

def current (m k : ℕ) (t : Fin 3) (e : Step M) :=
  displacement t e + Pointed.grad (gauge m k t) e

theorem free_jump (a : Root M) (y : M.Tape) : free (a.arrive y) = free a := by
  simp only [free,Root.arrive,mem_jump a.closed]

theorem current_zero (ha : Well m k a) (t : Fin 3) (y : M.Tape)
    (h : Walk (opp (mask a (wall m k))) 0 (a.D y)) : current m k t (a,y) = 0 := by
  have hh : Well m k (a.arrive y) := ha
  have hq := balance ha t h
  rw [← Root.arrive_eq] at hq
  change free a * (a.D y t:ℝ) + (gauge m k t (a.arrive y)-gauge m k t a) = 0
  rw [gauge,gauge,Extension.cut,Extension.cut,ite_eq_left ha,ite_eq_left hh,free_jump,← hq]
  ring

theorem free_current {y' : M.Tape} (ha : current m k t (a,y') ≠ 0) : a.i ∉ a.B := by
  intro h
  have hf : free a = 0 := ite_eq_left h
  have hz {b : Root M} (he : free b = 0) : gauge m k t b = 0 := by
    unfold gauge Extension.cut; simp [he]
  apply ha
  change free a * _ + (gauge m k t (a.arrive y')-gauge m k t a) = 0
  rw [hf,hz (by rw [free_jump,hf]),hz hf];ring

end Dyson.Core.Islands
