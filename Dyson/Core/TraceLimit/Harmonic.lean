module
public import Dyson.Core.TraceLimit.Bound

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

theorem cs (μ : Avg α) (f g : α → ℝ)
    (hx : μ (fun a => f a^2) ≤ X) (hy : μ (fun a => g a^2) ≤ Y) :
    |μ (fun a => f a*g a)| ≤ √X * √Y := by
  refine (μ.abs_le _).trans ?_
  simp only [abs_mul]
  exact schwarz μ _ _ (by simpa only [sq_abs] using hx) (by simpa only [sq_abs] using hy)

theorem z_one (H : ColdLimit s φ) : Tendsto Model.z φ (𝓝 1) := by
  simpa only [show Model.z = (fun M => exp (-M.h)) from rfl,neg_zero,exp_zero] using H.small.neg.rexp

def fund (s : ℝ) := 3*(|12*s+1|+|rate s|)+1
theorem fund_pos (s : ℝ) : 0 < fund s := by unfold fund;positivity

theorem energy_bound (H : ColdLimit s φ) : ∀ᶠ M in φ, energy (M:=M) value ≤ fund s := by
  filter_upwards [H.upper,H.time] with M hu ht
  refine (K3 M).trans ?_
  rw [ht];unfold fund;linarith [le_abs_self (rate s),le_abs_self (12*s+1)]

def stepPair (S : Bet) (M : Model) :=
  M.flow (fun e => grad value e * pay S e)

def rootPair (A : Pointed.Field) := stepPair (fun _ => A)

theorem harmonic (A : Pointed.Field) (M : Model) :
    rootPair A M + M.pool (fun a => A M a * Pointed.mean a) =
    M.flow (fun e => (1-M.z)*value (toPt e)*A M e.1) := by
  have he : M.pool (fun a => A M a * Pointed.mean a) = M.flow (fun e => dx e*A M e.1) := by
    simp only [flow_eq,dx,Avg.mul,Pointed.mean]
    apply congrArg M.pool.op;funext a;exact mul_comm ..
  rw [he,rootPair,stepPair,← Avg.add]
  conv => lhs;rw [← sub_zero (M.flow _),← orthogonal (A M),← Avg.sub]
  apply congrArg M.flow.op;funext e
  simp only [grad,pay,fromPt,martingale];ring

theorem loss (M : Model) (h : Pointed.response M ≤ 12*s+1) :
    M.flow (fun e => ((1-M.z)*value (toPt e))^2) ≤ (1-M.z)*(12*s+1) := by
  simp only [mul_pow,Avg.scale,toPt]
  rw [flow_end (fun a => value a ^ 2)]
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((potential_bound M).trans h) (sub_nonneg.mpr M.hz.2.le)

theorem K6 [φ.NeBot] (δ : Contrast φ) (H : ColdLimit s φ)
    (hA : Observable φ A) (hC : 0 < C) (hb : ∀ M a, |A M a| ≤ C) :
    δ (rootPair A) = 0 := by
  have ht := δ.observable H.samples (mult hA (drift H.toFine) hC hb)
  conv => lhs;rw [← add_zero (δ _),← ht,← δ.add]
  have hl : Tendsto (fun M => √((1-M.z)*(12*s+1))*√(C^2)) φ (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub (z_one H)).mul_const
      (12*s+1)).sqrt.mul_const (√(C^2))
  apply abs_nonpos_iff.mp
  apply le_trans _ (show (2:ℝ)*0 ≤ 0 by norm_num)
  apply δ.lim_le hl
  filter_upwards [H.upper] with M hu
  rw [harmonic]
  exact cs M.flow _ _ (loss M hu) (M.flow.le fun e =>
    sq_le_sq.mpr ((hb M e.1).trans (le_abs_self _)))

theorem local_zero [φ.NeBot] (δ : Contrast φ) (H : ColdLimit s φ)
    (h : Local φ (fun _ : Point => A)) : δ (rootPair A) = 0 := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  exact K6 δ H (h.obs 0) hC (hb 0)

end Dyson.Core.TraceLimit
