module
public import Dyson.Core.TraceLimit.Pair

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

def coefficient (s : ℝ) := 2*√(fund s)
theorem coefficient_pos (s : ℝ) : 0 < coefficient s :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (fund_pos _))

theorem step_le (δ : Contrast φ) (Hc : ColdLimit s φ)
    (h : Tendsto (fee S) φ (𝓝 X)) :
    |δ (stepPair S)| ≤ coefficient s * √X := by
  rw [coefficient,mul_assoc]
  apply δ.lim_le (h.sqrt.const_mul _)
  filter_upwards [energy_bound Hc] with M hm
  exact cs M.flow _ _ hm le_rfl

theorem combine (hx : 0 ≤ X) (hy : 0 ≤ Y) (n : ℕ) :
    √X + √(n:ℝ)*√Y ≤ √((n:ℝ)+1)*√(X+Y) := by
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ n+1)]
  apply Real.le_sqrt_of_sq_le
  have hh := sq_nonneg (√(n:ℝ)*√X-√Y)
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hx,Real.sq_sqrt hy] at hh
  rw [add_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt (by positivity),Real.sq_sqrt hy]
  linarith

theorem price_nn (W : Plan n) (M : Model) : 0 ≤ price W M :=
  (Traverse.law M n).ge fun _ => sq_nonneg _
theorem fee_nn (S : Bet) (M : Model) : 0 ≤ fee S M := M.flow.ge fun _ => sq_nonneg _

theorem martingale_bound [φ.NeBot] (δ : Contrast φ) (Hc : ColdLimit s φ)
    (h : Local φ W) (ht : Tendsto (price W) φ (𝓝 C)) :
    |δ (pair W)| ≤ coefficient s * (√(n:ℝ)*√C) := by
  induction n generalizing C with
  | zero =>
    have he : δ (pair W) = 0 := δ.kill ⟨0,by rw [funext (pair_zero _)];exact tendsto_const_nhds⟩
    simp [he]
  | succ n ih =>
    have H := Hc.toFine
    have hr := (h.rem H).past H
    obtain ⟨X,hx⟩ := (h.head H).fee H Hc.samples
    obtain ⟨Y,hy⟩ := hr.price H Hc.samples
    have hx0 := ge_of_tendsto hx (Eventually.of_forall (fee_nn _))
    have hy0 := ge_of_tendsto hy (Eventually.of_forall (price_nn _))
    have hh := le_of_tendsto_of_tendsto (hx.add hy) ht (Eventually.of_forall (decomp W))
    rw [disintegrate δ Hc h,Nat.cast_succ]
    apply (abs_add_le ..).trans
    apply (add_le_add (step_le δ Hc hx) (ih hr hy)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((combine hx0 hy0 n).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (by positivity)))
      (coefficient_pos s).le

theorem norm_bound [φ.NeBot] (δ : Contrast φ) (Hc : ColdLimit s φ)
    (h : Local φ W) (ht : ∀ᶠ M in φ, price W M ≤ C) :
    |δ (pair W)| ≤ coefficient s * (√(n:ℝ)*√C) := by
  obtain ⟨X,hx⟩ := h.price Hc.toFine Hc.samples
  exact (martingale_bound δ Hc h hx).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_tendsto hx ht)) (by positivity))
    (coefficient_pos s).le)

theorem pair_sub (U W : Plan n) :
    pair (fun l M a => U l M a - W l M a) = fun M => pair U M - pair W M := by
  funext M
  simp only [pair,Probe.read,mul_sub,Avg.sub]

theorem gap {U : Plan n} [φ.NeBot] (δ : Contrast φ) (Hc : ColdLimit s φ)
    (hU : Local φ (U : Plan n)) (hW : Local φ W)
    (ht : ∀ᶠ M in φ, Traverse.law M n (fun w => (read U w - read W w)^2) ≤ C) :
    |δ (pair U) - δ (pair W)| ≤ coefficient s * (√(n:ℝ)*√C) := by
  rw [← δ.sub,← pair_sub]
  exact norm_bound δ Hc (hU.sub hW) ht

end Dyson.Core.TraceLimit
