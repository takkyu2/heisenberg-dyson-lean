module
public import Dyson.Core.Boundary.Degree

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {P : ℕ} [NeZero P]

open Dyson.Core.Geometry

def extent (w : ι → Point × Fin 3) : ℕ :=
  univ.sup fun i => univ.sup fun j => ((w i).1 j).natAbs

theorem bound_extent (w : ι → Point × Fin 3) (i : ι) (j : Fin 3) :
    ((w i).1 j).natAbs ≤ extent w :=
  (le_sup (f:=fun j => ((w i).1 j).natAbs) (mem_univ j)).trans
    (le_sup (f:=fun i => univ.sup fun j => ((w i).1 j).natAbs) (mem_univ i))

def inside {d : ℕ} [NeZero d] (r : ℕ) (hd : d ≤ L) : Site d ↪ Site L :=
  (includeBox hd).trans (moveBy (fun _ => (r:ZMod L)))

theorem small_val (a : ℤ) (ha : 0 ≤ a) (hb : a < L) :
    (a:ZMod L).val = a.toNat := by
  rw [show (a:ZMod L) = (a.toNat:ZMod L) from by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ha],ZMod.val_natCast_of_lt (by omega)]

theorem shifted_val {a : ℕ} (b : ℤ) (ha : 0 ≤ (a:ℤ)+b) (hb : (a:ℤ)+b < L) :
    (((a:ZMod L)+b).val:ZMod P) = (a:ZMod P)+b := by
  have he := small_val (L:=L) ((a:ℤ)+b) ha hb
  push_cast at he
  rw [he,← Int.cast_natCast,Int.toNat_of_nonneg ha]
  push_cast;rfl

theorem compatible (w : ι → Point × Fin 3) (hL : n+1 ≤ L)
    (hr : n+1+2*extent w ≤ L) (H : L ≤ P) (y : Site (n+1)) (i : ι) :
    includeBox H (inside (extent w) hL y + proj L (w i).1) =
      includeBox H (inside (extent w) hL y) + proj P (w i).1 := by
  funext j
  have hj := ZMod.val_lt (y j)
  have he := bound_extent w i j
  set r := extent w
  change (((((r:ZMod L) + (y j).val) + ((w i).1 j:ZMod L)).val:ℕ):ZMod P) =
    ((((r:ZMod L) + (y j).val).val:ℕ):ZMod P) + ((w i).1 j:ZMod P)
  rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
  exact shifted_val _ (by omega) (by omega)

theorem sight_compatible [NeZero k] (w : ι → Point × Fin 3) (hL : n+1 ≤ L)
    (hr : n+1+2*extent w ≤ L) (H : L ≤ P) (y : Site (n+1))
    (F : Signals k ι → ℝ) (z : Scenario P k) :
    sight w F (inside (extent w) hL y) (pull (located (includeBox H)) z) =
    sight w F (includeBox H (inside (extent w) hL y)) z := by
  rw [sight,pull_comp,sight]
  congr 2
  funext i
  exact Prod.ext (compatible w hL hr H y i) rfl

end Dyson.Core.Boundary
