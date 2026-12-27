module
public import Dyson.Scales.Result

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

def U (μ : Mesh L) (a : Play L) := course μ a.2 a.1
def drift (μ : Mesh L) (a : Play L) := wind μ a.2 a.1
def advance (μ : Mesh L) (a : Play L) := U μ a *ᵥ drift μ a
def rev (a : Play L) : Play L := (a.1.reverse,a.2)

@[simp] theorem rev_rev (a : Play L) : rev (rev a) = a := by simp [rev]

def pair (g : Grid L s) (hh : 0 ≤ h) (F G : Pool.Field L) :=
  roots g hh fun u => F u.1 u.2 * G u.1 u.2

def size (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :=
  roots g hh fun u => (F u.1 u.2)^2

def rows (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :=
  roots g hh fun u => row g.p u.1.2 u.1.1 (F u.1) u.2

def form (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :=
  (1-exp (-h))*size g hh F+(exp (-h)/2)*rows g hh F

theorem size_nn (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    0 ≤ size g hh F := Avg.ge _ fun _ => sq_nonneg _

theorem rows_nn (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    0 ≤ rows g hh F := Avg.ge _ fun _ => Link.row_nn ..

theorem form_nn (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    0 ≤ form g hh F :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (size_nn ..))
    (mul_nonneg (by positivity) (rows_nn ..))

theorem pair_eq (g : Grid L s) (hh : 0 ≤ h) (F G : Pool.Field L) :
    pair g hh F G = g.lot hh (fun a => F a ⬝ᵥ G a) / Gas.vol L := roots_eq ..

theorem size_eq (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    size g hh F = g.lot hh (fun a => ∑ x, (F a x)^2) / Gas.vol L := roots_eq ..

theorem form_eq (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    form g hh F = g.lot hh (fun a => dir g.p a.2 a.1 (exp (-h)) (F a)) / Gas.vol L := by
  simp only [form,dir,size,rows,roots_eq,Avg.add,Avg.scale,add_div,mul_div_assoc']

theorem row_le_size (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    rows g hh F ≤ 4*size g hh F := by
  rw [rows,size_eq,roots_eq,mul_div_assoc',← Avg.scale]
  exact div_le_div_of_nonneg_right ((g.lot hh).mono fun a => Link.row_upper g.p a.2 a.1 (F a)) (Gas.vol_pos L).le

theorem form_le_size (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    form g hh F ≤ 2*size g hh F := by
  have hz := exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  unfold form
  linarith only [mul_le_mul_of_nonneg_left (row_le_size g hh F) (exp_pos (-h)).le,
    mul_le_mul_of_nonneg_right hz (size_nn g hh F)]

end Dyson.Lag
