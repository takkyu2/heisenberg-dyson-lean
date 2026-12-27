module
public import Dyson.Core.TraceLimit.Harmonic

@[expose] public section
noncomputable section
namespace Dyson.Core.TraceLimit
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}

def pair (W : Plan n) (M : Model) :=
  Traverse.law M n (fun w => addUp (grad value) n w * read W w)

theorem pair_eq (W : Plan n) (M : Model) :
    pair W M = Traverse.law M n (fun w => (value (endAt M n w)-value w.1) * read W w) := by
  simp only [pair,exact_grad]

theorem split (W : Plan (n+1)) (M : Model) :
    pair W M = stepPair (head W) M + pair (past W) M := by
  rw [pair,law_succ,stepPair,pair,← past_prod]
  simp only [add_cons,add_mul,Avg.add,Avg.scale,head_eq]

theorem pair_zero (W : Plan 0) (M : Model) : pair W M = 0 := by
  simp only [pair,addUp,zero_mul,Avg.const]

theorem pair_one (S : Bet) : pair (Probe.one S) = stepPair S := by
  funext M
  rw [pair,law_succ]
  simp only [add_cons,addUp,add_zero,read_first,Probe.one,Avg.const,stepPair]

def adj (S : Bet) : Pointed.Field := fun M a =>
  M.Fresh fun y => pay S (back a y,y)

theorem past_first (S : Bet) (n : ℕ) :
    past (first S n) = fun _ => adj S := by
  funext l M a
  unfold past samples adj
  apply congrArg M.Fresh.op;funext y
  change S ((back a y).D y) M (a.shift (-behind M a y)) =
    S ((back a y).D y) M (back a y)
  rw [← back_eq]

variable [φ.NeBot] (δ : Contrast φ) (Hc : ColdLimit s φ)
include Hc

theorem adj_local (h : Local φ S) :
    Local φ (fun _ : Point => adj S) := by
  have ht := (h.first 0).past Hc.toFine
  rw [past_first] at ht
  exact ht.comp (fun _ => ())

theorem predictable (h : Local φ (fun _ : Point => A)) (n : ℕ) :
    δ (pair (n:=n) (fun _ => A)) = 0 := by
  induction n generalizing A with
  | zero => exact δ.kill ⟨0,by simp only [show pair (n:=0) (fun _ => A) = fun _ => 0 from
                               funext (pair_zero _)];exact tendsto_const_nhds⟩
  | succ n ih =>
    let S : Bet := fun _ => A
    change δ (pair (first S n)) = _
    have hh : stepPair (head (first S n)) = rootPair A := by
      funext M
      simp only [stepPair,head_eq,read_first,Avg.const]
      rfl
    rw [funext (split (first S n)),δ.add,hh,past_first,local_zero δ Hc h,zero_add]
    exact ih (adj_local Hc h)

theorem disintegrate (h : Local φ T) :
    δ (pair T) = δ (stepPair (head T)) + δ (pair (past (rem T))) := by
  have he : pair (past (rem T)) = fun M =>
      pair (past T) M - pair (past (first (head T) n)) M := by
    funext M
    have eq (w : Path M n) : read (past (rem T)) w =
        read (past T) w - read (past (first (head T) n)) w := by
      simp only [past_eq,read_rem,Avg.sub,read_first]
    simp only [pair,eq,mul_sub,Avg.sub]
  rw [he,δ.sub,past_first,predictable δ Hc (adj_local Hc (h.head Hc.toFine)),
    sub_zero,funext (split T),δ.add]

theorem amplify (h : Local φ S) (hf : Fair S) (n : ℕ) :
    δ (pair (profit S n)) = n*δ (stepPair S) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact δ.kill ⟨0,by rw [funext (pair_zero _)];exact tendsto_const_nhds⟩
  | succ n ih =>
    have ht : stepPair (head (profit S (n+1))) = stepPair S := by
      funext M;simp only [stepPair,hf.hd]
    have hv : pair (past (rem (profit S (n+1)))) = pair (profit S n) := by
      funext M;simp only [pair,hf.prev]
    rw [disintegrate δ Hc (h.profit _),ht,hv,ih,Nat.cast_succ];ring

end Dyson.Core.TraceLimit
