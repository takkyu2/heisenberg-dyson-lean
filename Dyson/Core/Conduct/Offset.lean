module
public import Dyson.Core.Conduct.Distance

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

def offset (m k : ℕ) (a : Root M) := cut m k (fun b => (origin m k b 0:ℝ)) a

theorem offset_bound (hb : Booked s m k M) (hc : Arch.Frozen m) (D : Root M → ℝ) :
    M.pool (fun a => |offset m k a| * |D a|) ≤ Extension.budget m 1 * fourth M.pool D := by
  have hf (j : ℕ) :
      M.pool (fun a => Extension.fee m k j (offset m k) a ^ 2) ≤
        Extension.stretch m j ^ (2*1) * 1 := by
    rw [mul_one,Nat.mul_one]
    apply M.pool.le
    intro a
    have hp := Extension.stretch_ge m j
    by_cases ha : Band m k j a
    · simp only [Extension.fee,Ledger.one,ha,ite_true,one_mul,offset,cut,ha.well,origin]
      apply sq_le_sq.mpr
      rw [abs_of_pos (by linarith : 0 < Extension.stretch m j)]
      have hx := ha.arrow_near 0
      simp only [Pi.zero_apply,Nat.cast_mul,Nat.cast_ofNat] at hx
      unfold Extension.stretch
      have hx' : |arrow m k M a 0| ≤ (1024:ℤ)*Extension.radius m j := by rw [abs_le];omega
      exact_mod_cast hx'
    · simp [Extension.fee,Ledger.one,ha,sq_nonneg]
  have h₀ (a : Root M) (h : ¬Well m k a) : offset m k a = 0 := by simp [offset,cut,h]
  simpa only [sqrt_one,mul_one] using! Extension.pair_bound hb hc h₀
    (q:=1) (X:=1) (fun j _ => hf j) D

def corrected (m k : ℕ) (a : Root M) := smooth m k M a + offset m k a

theorem on_span (hb : Booked s m k M) (h : Spans m k N τ v a) :
    height a (neighbor m k v a) - height a (origin m k a) =
      (v 0:ℝ) + diff v (corrected m k) a := by
  have ha := h.well
  have hv : Well m k (a.shift v) := ha
  have hi : (a.shift (origin m k a)).i ∉ a.B := Extension.hole hb ha
  have hj : ((a.shift v).shift (origin m k (a.shift v))).i ∉ a.B := Extension.hole hb hv
  rw [height,height,neighbor,← Root.shift_shift,ite_eq_right hi,ite_eq_right hj]
  simp only [diff,corrected,smooth,Extension.extend,ha,hv,ite_true,offset,cut,
    stop,origin,Pi.add_apply,Int.cast_add]
  ring

end Dyson.Core.Conduct
