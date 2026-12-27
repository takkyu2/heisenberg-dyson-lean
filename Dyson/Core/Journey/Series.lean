module
public import Dyson.Core.Journey.Signal

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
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

def size (v : Point) := univ.sup (fun i => (v i).natAbs)

theorem size_le : size v ≤ r ↔ near 0 v r := by
  rw [size,Finset.sup_le_iff]
  simp only [mem_univ,true_implies,near,Pi.zero_apply]
  exact forall_congr' fun i => by omega

theorem sized (v : Point) : near 0 v (size v) := size_le.mp le_rfl

theorem step_count (M : Model) : ∃ r, ∀ e : Step M, steps e ≤ r := by
  let D := univ.image (fun v : M.Tape × M.Tape × Finset M.Grid × M.Grid =>
    Reach.length (renew v.2.2.1 (logbook v.1) (logbook v.2.1)) v.2.2.2)
  exact ⟨D.sup id,fun e => Finset.le_sup (f:=id)
    (show steps e ∈ D from mem_image.mpr ⟨(e.1.x,e.2,e.1.B,e.1.i),mem_univ _,rfl⟩)⟩

def price (v : Point) := (size v:ℝ)*ratio^size v

theorem price_nn (v : Point) : 0 ≤ price v := mul_nonneg (Nat.cast_nonneg _)
  (pow_nonneg ratio_range.1.le _)

theorem box_series : Summable (fun n : ℕ => vol n * (n*ratio^n)) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one 4
    (show ‖ratio‖ < 1 by rw [Real.norm_of_nonneg ratio_range.1.le];exact ratio_range.2)
  refine Summable.of_nonneg_of_le ?_ ?_ (ht.mul_left 27)
  · intro i;exact mul_nonneg (vol_pos _).le (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg ratio_range.1.le _))
  intro n
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  have hh : (1:ℝ) ≤ n := by exact_mod_cast h
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n:ℝ)+1)
    (show 2*(n:ℝ)+1 ≤ 3*n by linarith) 3
  apply le_trans (mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg ratio_range.1.le _)))
  exact le_of_eq (by ring)

theorem price_sum : Summable price := by
  apply summable_of_sum_le (fun v => price_nn v) (c:=∑' n : ℕ, vol n * (n*ratio^n))
  intro D
  apply le_trans _ (box_series.sum_le_tsum (D.image size)
    (fun n _ => mul_nonneg (vol_pos _).le (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg ratio_range.1.le _))))
  rw [← sum_fiberwise_of_maps_to (g:=size) (t:=D.image size) (fun x hx => mem_image_of_mem size hx)]
  apply sum_le_sum
  intro i _
  let A := D.filter (fun v => size v = i)
  have ha : A ⊆ cube 0 i := fun _ h => mem_cube.mpr (size_le.mp (mem_filter.mp h).2.le)
  have hc : (A.card:ℝ) ≤ vol i := by
    rw [← card_real (0:Point) i];exact_mod_cast card_le_card ha
  rw [sum_congr (s₂:=A) rfl (g:=fun _ => (i:ℝ)*ratio^i) (fun v hv => by
    rw [price,(mem_filter.mp hv).2]),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ratio_range.1.le _))

end Dyson.Core.Journey
