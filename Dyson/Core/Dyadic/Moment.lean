module
public import Dyson.Core.Dyadic.Box

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)
open Arch (tape)
variable {W : Edge L → ℝ}

def scale (N : ℕ) := √((N:ℝ)^3)
def clamp (s : ℝ) := 16384 * exp s
theorem scale_pos (N : ℕ) [NeZero N] : 0 < scale N := by
  unfold scale;have := NeZero.pos N;positivity
theorem clamp_pos (s : ℝ) : 0 < clamp s := by unfold clamp;positivity

theorem box_cost (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hs : Bracket s m)
    (hh : 0 ≤ h) (N : ℕ) [NeZero N] (hn : N ≤ L) (t : Fin 3) (i : Site L) :
    ∀ᶠ j in atTop, ∀ hp : dt s m j ∈ Set.Icc (0:ℝ) 1,
      assess (many L hp (slices m j)).trial (exp (-h)) ∅ (fun b B =>
       (scale N * boxAvg N (read t (tape L hp (slices m j) b) B) i)^4) ≤ clamp s := by
  have hb := budget t i N hs.pos.le
  have ht : Diamagnetic.budget s (-test t i N) ≤ s := by
    simpa only [Diamagnetic.budget,Pi.neg_apply,mul_neg,cosh_neg] using hb
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  filter_upwards [BoxFlux.bothSides hL hs hh hb,BoxFlux.bothSides hL hs hh ht] with j hj hu
  intro hp
  apply le_trans _ ((mul_le_mul_of_nonneg_left (add_le_add (hj hp) (hu hp))
    (by norm_num : (0:ℝ) ≤ 4096)).trans_eq (by rw [clamp];ring))
  rw [← assess_add,← assess_scale]
  apply assess_mono _ _ hz
  intro b B _
  let l := tape L hp (slices m j) b
  have hn' : integral (-test t i N) B l = -integral (test t i N) B l := by
    simp only [Shelter.line,Pi.neg_apply,neg_mul,sum_neg_distrib]
  have he : scale N * boxAvg N (read t l B) i = 2 * integral (test t i N) B l := by
    rw [average hn,beam]
    have ht := scale_pos N
    have hq : scale N^2=(N:ℝ)^3 := Real.sq_sqrt (by positivity)
    change _ = 2 * (1/(2*scale N) * (_ * _))
    field_simp
    rw [hq,mul_comm]
  change (scale N * boxAvg N (read t l B) i)^4 ≤ 4096*(exp (integral (test t i N) B l) +
    exp (integral (-test t i N) B l))
  rw [he,hn',mul_pow]
  linarith only [Diamagnetic.exp_fourth (integral (test t i N) B l)]

def Check (s : ℝ) (L n : ℕ) [NeZero L] (p h : ℝ) :=
  ∀ N : ℕ, ∀ [NeZero N], N ≤ L → ∀ t i, weigh (n:=n) (L:=L) p h
    (fun x B => (scale N * boxAvg N (read t (logbook x) B) i)^4) ≤ clamp s

theorem all_boxes (hL : 3 ≤ L) (hs : Bracket s m) (hh : 0 ≤ h) :
    ∀ᶠ j in atTop, dt s m j ∈ Set.Icc (0:ℝ) 1 → Check s L (slices m j) (dt s m j) h := by
  let P := ↥(Icc 1 L)
  let he (N : P) : NeZero N.1 := ⟨by have := (mem_Icc.mp N.2).1;omega⟩
  have hr := eventually_all.mpr fun N : P => eventually_all.mpr fun t =>
    eventually_all.mpr fun i => box_cost L hL hs hh N.1 (mem_Icc.mp N.2).2 t i
  filter_upwards [hr] with j hj
  intro hp N hN hn t i
  let F (l : Strip L) B := (scale N * boxAvg N (read t l B) i)^4
  rw [← Refresh.assess_eq hL hp (slices m j) F h]
  exact hj ⟨N,mem_Icc.mpr ⟨NeZero.one_le,hn⟩⟩ t i hp

end Dyson.Core.Dyadic
