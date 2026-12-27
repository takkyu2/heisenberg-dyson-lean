module
public import Dyson.Lag.Flip

@[expose] public section
noncomputable section
namespace Dyson.Lag
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Pool
open Dyson.Core.Ledger (one_le one_nn)
open Dyson.Drag (wind)
open Dyson.Flood (course backwards)
open Dyson.Link (row dir Valid Sample)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v : Site L → ℝ} {z : ℝ} {α : Type}
variable {F G H : Pool.Field L}

def potential (μ : Mesh L) (z : ℝ) (a : Play L) := Arc.potential z (sheet μ a.2 a.1)
def future (μ : Mesh L) (z : ℝ) (a : Play L) := U μ a *ᵥ potential μ z a

theorem solve (hz : z ∈ Set.Ico (0:ℝ) 1) (μ : Mesh L) (a : Play L)
    (ht : travel a.2 a.1 = a.2) :
    potential μ z a = drift μ a + z • future μ z a := by
  have he := Arc.bellman hz (sheet_sub μ a.2 a.1)
  have hf (x : Site L) (hx : x ∈ travel a.2 a.1) : potential μ z a x = 0 := by
    rw [ht] at hx
    have hh := congrFun he x
    change _ = wind μ a.2 a.1 x at hh
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
      Drag.zero_row _ hx,zero_mul,sum_const_zero,mul_zero,sub_zero,Drag.blocked _ hx,potential] using hh
  unfold potential at hf
  rw [Drag.action μ a.2 a.1 _ hf] at he
  exact sub_eq_iff_eq_add.mp he

theorem future_eq (hz : z ∈ Set.Ico (0:ℝ) 1) (μ : Mesh L) (a : Play L)
    (ht : travel a.2 a.1 = a.2) :
    future μ z a - z • (U μ a *ᵥ future μ z a) = advance μ a := by
  apply sub_eq_iff_eq_add.mpr
  conv => lhs;rw [future,solve hz μ a ht,mulVec_add,Matrix.mulVec_smul]
  rfl

theorem exp_mem (hh : 0 < h) : exp (-h) ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)⟩

theorem future_form (g : Grid L s) (hh : 0 < h) :
    form g hh.le (future g.p (exp (-h))) =
      pair g hh.le (future g.p (exp (-h))) (advance g.p) := by
  rw [form_eq,pair_eq];congr 1;apply same_lot
  intro r _ B ht
  rw [Link.dir_eq]
  exact congrArg (fun w => future g.p (exp (-h)) (r,B) ⬝ᵥ w)
    (future_eq (exp_mem hh) g.p (r,B) ht)

end Dyson.Lag
