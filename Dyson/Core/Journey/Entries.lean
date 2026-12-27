module
public import Dyson.Core.Journey.Far

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open Reach hiding fourth
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}
open Extension (fourth fourth_nn)
variable {D G : Step M → ℝ} {F U : Root M → ℝ}
variable {X Y : ℝ}
open Extension (diff)

def entry (F : Root M → ℝ) (v : Point) (D : Step M → ℝ) :=
  M.flow (fun e => diff v F e.1 * D e)

theorem entry_project (F : Root M → ℝ) (v : Point) (D : Step M → ℝ) :
    entry F v D = M.pool (fun a => diff v F a * project D a) := by
  rw [entry,flow_eq]
  exact congrArg M.pool.op (funext fun a =>
    M.Fresh.scale (diff v F a) (fun y => D (a,y)))

theorem Slope.entry_bound (h : Slope F X) (hD : M.flow (fun e => D e^8) ≤ Y)
    (hs : ∀ e, D e ≠ 0 → size v ≤ steps e) :
    |entry F v D| ≤ (3*X*pref M.temp Y) * price v := by
  apply (M.flow.abs_le _).trans
  simpa only [abs_mul] using h.step hD hs

theorem series (D : Point → Step M → ℝ) (F : Root M → ℝ)
    (R : Step M → ℝ) (h : ∀ e, ∀ r, steps e ≤ r →
      (∑ v ∈ cube 0 r, diff v F e.1 * D v e) = R e)
    (hd : ∀ v e, D v e ≠ 0 → size v ≤ steps e) :
    HasSum (fun v => entry F v (D v)) (M.flow R) := by
  obtain ⟨r,hr⟩ := step_count M
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (cube 0 r)] with A hA
  change ∑ v ∈ A, M.flow (fun e => diff v F e.1 * D v e) = _
  rw [← Avg.sum M.flow A (fun v e => diff v F e.1 * D v e)]
  congr 1
  funext e
  rw [← h e r (hr e)]
  symm
  exact sum_subset hA fun v _ hv => by
    rw [show D v e = 0 from by
      by_contra ht; exact hv (mem_cube.mpr (size_le.mp ((hd v e ht).trans (hr e)))),mul_zero]

def onHop (v : Point) (D : Step M → ℝ) (e : Step M) :=
  if v=Pointed.hop e then D e else 0

theorem onHop_near (v : Point) (e : Step M) (h : onHop v D e ≠ 0) :
    size v ≤ steps e := by
  have he : v = Pointed.hop e := by by_contra hn;simp [onHop,hn] at h
  rw [he];exact size_le.mpr (short e)

theorem onHop_eight (h : M.flow (fun e => D e^8) ≤ X) (v : Point) :
    M.flow (fun e => onHop v D e ^ 8) ≤ X := by
  apply le_trans _ h;apply M.flow.mono
  intro e
  rw [onHop];split
  · exact le_rfl
  rw [zero_pow (by decide : 8 ≠ 0)]; positivity

theorem hop_series (F : Root M → ℝ) (D : Step M → ℝ) :
    HasSum (fun v => entry F v (onHop v D))
      (M.flow (fun e => Pointed.grad F e * D e)) := by
  apply series (fun v => onHop v D) F _ _ onHop_near
  intro e r hr
  have he := mem_cube.mpr ((short e).mono hr)
  simp only [onHop,mul_ite,mul_zero,sum_ite_eq',he,ite_true]
  rw [Pointed.grad,step_eq];rfl

end Dyson.Core.Journey
