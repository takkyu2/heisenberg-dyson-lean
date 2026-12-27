module
public import Dyson.Screen.Drift
public import Dyson.Screen.Scale

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

theorem splice_assoc (X Y Z : Aug (Site L)) :
    splice (splice X Y) Z = splice X (splice Y Z) := by
  apply block_ext
  · simp only [splice_kernel,Matrix.mul_assoc]
  · simp [splice_drift,splice_kernel,mulVec_add,mulVec_mulVec,add_assoc]
  · simp [splice_rear,splice_kernel,add_vecMul,vecMul_vecMul,add_assoc]
  simp [splice_work,splice_drift,splice_rear,dotProduct_add,add_dotProduct,Matrix.dotProduct_mulVec]
  ring

theorem idle_sheet (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    splice (raw (idle _) B) (sheet μ B r) = sheet μ B r := by
  simpa only [List.nil_append,sheet_nil,travel_nil] using (sheet_join μ B [] r).symm

theorem idle_finish (r : Story L) (B : Finset (Site L)) :
    splice (raw (roll r) B) (raw (idle _) (travel B r)) = raw (roll r) B := by
  rw [show travel B r = forward (roll r) B from rfl,← raw_splice,← roll_nil,
    ← roll_join,List.append_nil]

def bind (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :=
  splice (raw (roll r) B) (sheet μ (travel B r) w)

def bump (B : Finset (Site L)) (s : Finset (Edge L)) :=
  raw (idle _) B + ∑ a ∈ s,wedge B a

def insertAt (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) (X : Aug (Site L)) :=
  splice (raw (roll r) B) (splice X (sheet μ (travel B r) w))

def scene (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) (s : Finset (Edge L)) :=
  insertAt μ B r w (bump (travel B r) s)

def outline (B : Finset (Site L)) (r w : Story L) := record B (r++none::w)

def Accepted (μ : Mesh L) (B : Finset (Site L)) (f : Story L → Aug (Site L) → ℝ)
    (K : ℝ) :=
  0 ≤ K ∧ (∀ r, Test (f r)) ∧ ∀ r w s, |f (outline B r w) (scene μ B r w s)| ≤
    exp (K*(1+effort μ r+effort μ w))

variable {f : Story L → Aug (Site L) → ℝ} {K : ℝ}

theorem Accepted.local (hf : Accepted μ B f K) (r w : Story L) :
    |μ.atom (fun c => f (record B ((r++[c])++w)) (bind μ B (r++[c]) w)) -
      μ.atom (fun c => f (record B (r++c::w)) (bind μ B r (c::w)))| ≤
        defect L*μ.d^2*exp (K*(1+effort μ r+effort μ w)) := by
  let A := travel B r
  let g (c : Tick L) (X : Aug (Site L)) :=
    f (record B r ++ (c::record (send A c) w))
      (splice (raw (roll r) B) (splice X (sheet μ (send A c) w)))
  have hg : Test (g none) := ((hf.2.1 _).left _).right _
  have hb (s : Finset (Edge L)) :
      |g none (raw (idle _) A+∑ a ∈ s,wedge A a)| ≤ exp (K*(1+effort μ r+effort μ w)) := by
    unfold g;rw [send_nil]
    simpa only [A,scene,insertAt,bump,outline,record_join,record,seen,send_nil] using hf.2.2 r w s
  have he (c : Tick L) : roll [c] = atTick c := by simp only [roll_front,roll_nil,Core.follow,idle,add_zero];rfl
  have h₁ (c : Tick L) : g (seen A c) (raw (atTick c) A) =
      f (record B ((r++[c])++w)) (bind μ B (r++[c]) w) := by
    simp only [g,send_seen,List.append_assoc,List.cons_append,List.nil_append,record_join,record,
      bind,travel_join,travel_front,travel_nil,roll_join,he,raw_splice,splice_assoc,A]
    rfl
  have h₂ (c : Tick L) : g (seen A c) (layer μ A c) =
      f (record B (r++c::w)) (bind μ B r (c::w)) := by
    simp only [g,send_seen,record_join,record,bind,sheet_front,A]
  simpa only [h₁,h₂] using pulse μ A g hg (exp_pos _).le hb

end Dyson.Screen
