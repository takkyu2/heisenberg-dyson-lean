module
public import Dyson.Core.TraceLimit.Dual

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
variable {f g : Data} {δ : Contrast φ}

namespace Contrast
variable (δ : Contrast φ)

theorem add (f g : Data) : δ (fun M => f M + g M) = δ f + δ g := map_add _ f g
theorem sub (f g : Data) : δ (fun M => f M - g M) = δ f - δ g := map_sub _ f g
theorem mul (f : Data) (c : ℝ) : δ (fun M => f M*c) = δ f*c := by
  simp only [mul_comm _ c];exact map_smul δ.op c f
theorem scale (c : ℝ) (f : Data) : δ (fun M => c*f M) = c*δ f := map_smul δ.op c f
theorem div (f : Data) (c : ℝ) : δ (fun M => f M/c) = δ f/c := by
  simp only [div_eq_mul_inv,δ.mul]
theorem sum (u : Finset α) (F : α → Data) :
    δ (fun M => ∑ i ∈ u, F i M) = ∑ i ∈ u, δ (F i) := by
  rw [← map_sum];apply congrArg δ.op;funext M;simp only [Finset.sum_apply]

theorem eq (h : f =ᶠ[φ] g) : δ f = δ g := by
  rw [← sub_eq_zero,← δ.sub]
  refine δ.kill ⟨0,tendsto_const_nhds.congr' ?_⟩
  exact h.mono fun _ he => (sub_eq_zero.mpr he).symm

theorem lim_le (hg : Tendsto g φ (𝓝 C)) (h : ∀ᶠ M in φ, |f M| ≤ g M) :
    |δ f| ≤ 2*C := by
  apply le_of_forall_pos_le_add
  intro ε he
  have hh : ∀ᶠ M in φ, |f M| ≤ C+ε/2 := by
    filter_upwards [h,hg.eventually (gt_mem_nhds (lt_add_of_pos_right C (half_pos he)))]
      with M hf ht using hf.trans ht.le
  linarith only [δ.le hh]

theorem null (h : ∀ ε > 0, ∀ᶠ M in φ, |f M| ≤ ε) : δ f = 0 := by
  apply abs_nonpos_iff.mp;apply le_of_forall_pos_le_add
  intro ε he;linarith only [δ.le (h _ (half_pos he))]

theorem approx (h : ∀ ε > 0, ∃ g : Data, δ g = 0 ∧ ∀ᶠ M in φ, |f M-g M| ≤ ε) :
    δ f = 0 := by
  apply abs_nonpos_iff.mp;apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨g,hg,ht⟩ := h _ (half_pos he)
  have hu := δ.le (f:=fun M => f M-g M) ht
  rw [δ.sub,hg,sub_zero] at hu;linarith

theorem vanish (h : ∀ ε > 0, |δ f| ≤ ε) : δ f = 0 := by
  apply abs_nonpos_iff.mp;apply le_of_forall_pos_le_add
  intro ε he;rw [zero_add];exact h ε he

theorem observable [φ.NeBot] (E : Empirical φ) (hA : Observable φ A) :
    δ (fun M => M.pool (A M)) = 0 := δ.kill (hA.settles E)

end Contrast

end Dyson.Core.TraceLimit
