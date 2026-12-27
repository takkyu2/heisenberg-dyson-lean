module
public import Dyson.Core.Conduct.Slope

@[expose] public section
noncomputable section
namespace Dyson.Core.Conduct
open Finset Matrix Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Enclosure (Link Graph network edge Spans origin neighbor)
open Extension (Band arrow stop cut diff fourth)
open Tie (smooth)
open Shelves (Well Width Booked)
open Dilute (Bracket)
open Probe (ahead prob)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {m k j N : ℕ} {s τ C ε : ℝ}
variable {M : Model} {a : Root M} {u v w : Point} {G : Graph}
variable {F D : Root M → ℝ}

theorem discard (hu : Journey.Slope (M:=M) F C)
    (hv : near 0 v 1) (P : Root M → Prop)
    (hp : M.pool (fun a => Ledger.one (P a)) ≤ ε) :
    M.pool (fun a => |diff v F a| * Ledger.one (P a)) ≤ C*√(√ε) := by
  let D (a : Root M) := Ledger.one (P a)
  have he (a : Root M) : D a^4 = D a := by simp [D,Ledger.one]
  have hd : fourth M.pool D ≤ √(√ε) := by
    unfold fourth
    simp only [he]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hp)
  simpa only [D,abs_of_nonneg (Ledger.one_nn _)] using
    (hu.2 v hv D).trans (mul_le_mul_of_nonneg_left hd hu.1)

def axis : Point := fun _ => 1

theorem small_axis : near 0 axis 1 := by
  intro i;norm_num [axis]

theorem total_shift (F : Root M → ℝ) :
    M.pool (fun a => 1+diff axis F a) = 1 := by
  rw [Avg.add,Avg.const]
  unfold diff
  rw [Avg.sub,pool_shift,sub_self,add_zero]

theorem mean_bound (hb : Booked s m k M) (hu : Journey.Slope (M:=M) (corrected m k) C)
    (hp : M.pool (fun a => Ledger.one (¬Spans m k N τ axis a)) ≤ ε)
    {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ (a : Root M) (u v : Point), near 0 u N → near 0 v N →
      Link (network N τ a) u v → |height a v-height a u| ≤ c*total N a) :
    1 ≤ c*(cube 0 N).card*√(2*Pointed.response M) + ε + C*√(√ε) := by
  have ht := mul_le_mul_of_nonneg_left (loss_bound M)
    (show 0 ≤ c*((cube 0 N).card:ℝ) by positivity)
  rw [mul_assoc,← total_mean,← Avg.scale] at ht
  refine le_trans ?_ (add_le_add (add_le_add ht hp)
    (discard hu small_axis (fun a => ¬Spans m k N τ axis a) hp))
  rw [← total_shift (M:=M) (corrected m k),← Avg.add,← Avg.add]
  apply M.pool.mono
  intro a
  by_cases ha : Spans m k N τ axis a
  · simp only [Ledger.one,ha,not_true_eq_false,ite_false,add_zero,mul_zero]
    have hh := hd a _ _ ha.start ha.finish ha.both
    rw [on_span hb ha,show (axis 0:ℝ) = 1 by simp [axis]] at hh
    exact (le_abs_self _).trans hh
  simp only [Ledger.one,ha,not_false_eq_true,ite_true,mul_one]
  exact add_le_add (le_add_of_nonneg_left (mul_nonneg hc (total_nn ..))) (le_abs_self _)

end Dyson.Core.Conduct
