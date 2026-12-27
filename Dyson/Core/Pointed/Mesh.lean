module
public import Dyson.Core.Pointed.Sum

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}
open Dilute
variable {u : ℕ} {b : I → ℕ} {t : I → ℝ}

def scale (u m : ℕ) := slices u (m+1)
def refineAt (j m : ℕ) := res j*(m+1)
def rows (j u m : ℕ) := res j * scale u m

theorem rewrite_rows (j u m : ℕ) : rows j u m = slices u (refineAt j m) := by
  unfold rows scale refineAt slices quarter;ring

theorem rows_pos (j u m : ℕ) : 0 < rows j u m := by
  rw [rewrite_rows];exact slices_pos _ (Nat.mul_pos (NeZero.pos _) (by omega))

theorem refine_top (j : ℕ) : Tendsto (refineAt j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b;filter_upwards [eventually_ge_atTop b] with n hn
  exact le_trans (Nat.le_succ_of_le hn) (Nat.le_mul_of_pos_left _ (NeZero.pos _))

theorem scale_top (u : ℕ) : Tendsto (scale u) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b;filter_upwards [eventually_ge_atTop b] with n hn
  exact (Nat.le_succ_of_le hn).trans ((Nat.le_mul_of_pos_right _ (pow_pos (Dilute.length_pos u) 2)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))

def grid (hs : Bracket s u) (h : ℝ) (j m : ℕ) : Model where
  j := j
  n := rows j u m
  p := min (1/120) (s/rows j u m)
  h := if 0 < h then h else 1
  nonempty := (rows_pos _ _ _).ne'
  fine := dvd_mul_right _ _
  small := by linarith [min_le_left ((1:ℝ)/120) (s/rows j u m)]
  pos := le_min (by norm_num) (div_nonneg hs.pos.le (Nat.cast_nonneg _))
  field := by split <;> positivity

theorem grid_at (hs : Bracket s u) (h : ℝ) (j : ℕ) :
    ∀ᶠ n in atTop, (grid hs h j n).p = dt s u (refineAt j n) := by
  have he := (dt_zero s u).comp (refine_top j)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/120))] with n hn
  change min (1/120:ℝ) (s/rows j u n) = _
  rw [rewrite_rows]; exact min_eq_right (le_of_lt hn)

theorem grid_temp (hs : Bracket s u) (h : ℝ) (j : ℕ) :
    ∀ᶠ n in atTop, (grid hs h j n).temp = s := by
  filter_upwards [grid_at hs h j] with n hn
  rw [Model.temp,hn,show (grid hs h j n).n = rows j u n from rfl,dt,← rewrite_rows,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr (rows_pos _ _ _)).ne']

theorem grid_field (hs : Bracket s u) (hh : 0 < h) (j n : ℕ) :
    (grid hs h j n).h = h := ite_eq_left hh

theorem grid_response (hs : Bracket s u) (hh : 0 < h) (j : ℕ) :
    Tendsto (fun n => response (grid hs h j n)) atTop (𝓝 (Ry (side j) 1 s (h*(side j:ℝ)^3))) := by
  have hl : 3 ≤ side j := le_trans (by decide) (side_ge _)
  have ht := (Arc.gain_limit hl hs (mul_pos hh (volume_pos (side j)))).comp (refine_top j)
  rw [mul_div_cancel_right₀ _ (volume_pos (side j)).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [grid_at hs h j] with n hn
  simp only [Function.comp_apply,response,Model.z,hn,grid_field hs hh]
  rw [show (grid hs h j n).n = rows j u n from rfl,rewrite_rows];rfl

end Dyson.Core.Pointed
