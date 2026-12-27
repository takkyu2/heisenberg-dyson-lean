module
public import Dyson.Core.Dyadic.Moment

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

def Good (s : ℝ) (M : Model) := Check s M.L M.n M.p M.h

theorem stage_good (hs : Bracket s m) (l : Filter I) (b : I → ℕ) (u : I → ℝ) :
    ∀ᶠ M in stage hs l b u, Good s M := by
  rw [stage,eventually_map,eventually_curry_iff]
  apply Eventually.of_forall
  intro i
  let h := if 0 < u i then u i else 1
  have hh : 0 ≤ h := by unfold h; split <;> linarith
  have hl := (grid hs (u i) (b i) 0).hL
  filter_upwards [grid_at hs (u i) (b i),(refine_top (b i)).eventually (all_boxes hl hs hh)]
    with n hn hu
  have hp := (grid hs (u i) (b i) n).hp
  rw [hn] at hp
  unfold Good
  rw [hn,show (grid hs (u i) (b i) n).n = rows (b i) m n from rfl,rewrite_rows]
  exact hu hp

theorem good (hs : Bracket s m) : ∀ᶠ M in together hs, Good s M :=
  eventually_sup.mpr ⟨stage_good hs _ _ _,stage_good hs _ _ _⟩

def box (N : ℕ) [NeZero N] (t : Fin 3) (a : Root M) :=
  boxAvg N (read t (logbook a.x) a.B) a.i

def norm (s : ℝ) := √(√(clamp s))

theorem norm_nn (s : ℝ) : 0 ≤ norm s := sqrt_nonneg _

theorem Good.four (hg : Good s M) (hN : N ≤ M.L) (t : Fin 3) :
    fourth M.pool (box N t) ≤ norm s / scale N := by
  have he : M.pool (fun a => (scale N * box N t a)^4) ≤ clamp s :=
    Shelves.conditional M (fun i x B => (scale N * boxAvg N (read t (logbook x) B) i)^4)
      (hg N hN t)
  simp only [mul_pow,Avg.scale] at he
  have hh := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he)
  have hp := scale_pos N
  rw [show 4=2*2 from rfl,pow_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq hp.le] at hh
  exact (le_div_iff₀' hp).mpr hh

end Dyson.Core.Dyadic
