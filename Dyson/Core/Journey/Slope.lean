module
public import Dyson.Core.Journey.Series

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
variable {X Y : ℝ}
open Extension (diff)

def Slope (F : Root M → ℝ) (X : ℝ) :=
  0 ≤ X ∧ ∀ v, near 0 v 1 → ∀ G : Root M → ℝ,
    M.pool (fun a => |diff v F a| * |G a|) ≤ X * fourth M.pool G

theorem slope (hb : Shelves.Booked s m k M) (hc : Arch.Frozen m) (F : Root M → ℝ) :
    Slope (Extension.extend m k F) (Extension.constant s m * √(Extension.energy F)) :=
  ⟨mul_nonneg (Extension.constant_nn ..) (Real.sqrt_nonneg _),fun _ h => Extension.K5 hb hc h F⟩

theorem fourth_shift (F : Root M → ℝ) (v : Point) :
    fourth M.pool (fun a => F (a.shift v)) = fourth M.pool F := by
  unfold Extension.fourth
  rw [pool_shift (fun a => F a^4) v]

theorem pool_back (F G : Root M → ℝ) (v : Point) :
    M.pool (fun a => F (a.shift v)*G a) = M.pool (fun a => F a * G (a.shift (-v))) := by
  rw [← pool_shift (fun a => F a * G (a.shift (-v))) v]
  simp only [Root.shift_shift,add_neg_cancel,Root.shift_zero]

theorem Slope.taxi_le (h : Slope F X) (v : Point) (G : Root M → ℝ) :
    M.pool (fun a => |diff v F a| * |G a|) ≤ taxi v 0 * (X*fourth M.pool G) := by
  induction hn : taxi v 0 using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    have hp := h.1
    have hq := fourth_nn M.pool G
    by_cases he : v = 0
    · simp [he,diff,Root.shift_zero];positivity
    obtain ⟨z,hs,_,ht⟩ := towards he
    let w := v-z
    have hw : near 0 w 1 := by simpa [w,sub_eq_add_neg,add_comm] using hs.symm.short.shift (-z)
    have hh : M.pool (fun a => |diff w F (a.shift z)| * |G a|) ≤ X * fourth M.pool G := by
      rw [pool_back (fun a => |diff w F a|) (fun a => |G a|) z]
      exact (h.2 w hw (fun a => G (a.shift (-z)))).trans_eq (by rw [fourth_shift])
    rw [hn] at ht
    apply le_trans _ ((add_le_add hh (ih _ ht z rfl)).trans _)
    · rw [← Avg.add];apply M.pool.mono
      intro a
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simp only [diff,Root.shift_shift,w,add_sub_cancel]
      exact abs_sub_le _ _ _
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+taxi z 0 ≤ n by omega)) (by positivity)

theorem Slope.bound (h : Slope F X) (hv : near 0 v r) (G : Root M → ℝ) :
    M.pool (fun a => |diff v F a| * |G a|) ≤ 3*r * (X*fourth M.pool G) := by
  have hp := h.1
  have hq := fourth_nn M.pool G
  exact (h.taxi_le v G).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast taxibound hv.symm) (by positivity))

theorem Slope.translate (h : Slope F X) (w : Point) :
    Slope (fun a => F (a.shift w)) X := by
  refine ⟨h.1,fun v hv G => ?_⟩
  have he (a : Root M) : diff v (fun a => F (a.shift w)) a = diff v F (a.shift w) := by
    simp only [diff,Root.shift_shift,add_comm v w]
  simp only [he]
  rw [pool_back (fun a => |diff v F a|) (fun a => |G a|) w]
  exact (h.2 v hv (fun a => G (a.shift (-w)))).trans_eq (by rw [fourth_shift])

end Dyson.Core.Journey
