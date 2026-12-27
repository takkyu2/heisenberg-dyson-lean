module
public import Dyson.Entry.Bounded
public import Dyson.Entry.Diagonal

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def patch (B : Finset (Site L)) (x y : Site L) : M (Site L) :=
  Matrix.of fun i j => if i = x ∧ x ∉ B ∧ y = j then 1 else 0

def start (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r : Story L) :=
  patch B x (dest r x) + kernel (sheet μ (insert x B) r)

def finish (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :=
  kernel (sheet μ (travel B r) w)

def roundTrip (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r w : Story L) :=
  start μ B x r * finish μ B r w

def toll (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (z : ℝ) (r w : Story L) :=
  visit z (roundTrip μ B x r w) x

theorem patch_raw (B : Finset (Site L)) (x : Site L) (r : Story L) :
    patch B x (dest r x) + kernel (raw (roll r) (insert x B)) = kernel (raw (roll r) B) := by
  ext i j
  simp only [patch,Matrix.add_apply,Matrix.of_apply,raw_row,mem_insert,roll_perm]
  by_cases h : i = x
  · subst i;split_ifs <;> simp_all
  simp [h];congr 1

theorem start_sub (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r : Story L) :
    Submarkov (start μ B x r) := by
  have h := sheet_sub μ (insert x B) r
  constructor
  · intro i j
    unfold start
    rw [Matrix.add_apply]
    exact add_nonneg (by simp [patch];split <;> norm_num) (h.nonneg ..)
  intro i
  by_cases hi : i = x
  · subst i
    have hh (j : Site L) : kernel (sheet μ (insert x B) r) x j = 0 := by
      rw [kernel_apply,sheet,Matrix.of_apply]
      simp only [← kernel_apply,raw_row,mem_insert,true_or,↓reduceIte,ite_self,Avg.const]
    simp [start,hh,patch,ite_and]
    split <;> norm_num
  simpa [start,patch,hi] using h.total i

theorem finish_sub (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    Submarkov (finish μ B r w) := sheet_sub ..

theorem round_sub (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r w : Story L) :
    Submarkov (roundTrip μ B x r w) := (start_sub ..).mul (finish_sub ..)

theorem toll_bound (hz : z ∈ Set.Ico (0:ℝ) 1) (μ : Mesh L) (B : Finset (Site L))
    (x : Site L) (r w : Story L) :
    |toll μ B x z r w| ≤ 1/(1-z)+1 :=
  (abs_sub ..).trans (add_le_add (inv_bound (round_sub ..) hz _ _) (by norm_num))

theorem travel_first (B : Finset (Site L)) (x : Site L) (r : Story L) :
    travel B (record (insert x B) r) = travel B r :=
  image_congr fun _ hi => recorded r (mem_insert_of_mem hi)

@[simp] theorem start_record (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r : Story L) :
    start μ B x (record (insert x B) r) = start μ B x r := by
  simp only [start,recorded r (mem_insert_self x B),sheet_record]

@[simp] theorem finish_record (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    finish μ B r (record (travel B r) w) = finish μ B r w := by simp [finish]

@[simp] theorem finish_first (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r w : Story L) :
    finish μ B (record (insert x B) r) w = finish μ B r w := by simp [finish,travel_first]

@[simp] theorem toll_first (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r w : Story L) :
    toll μ B x z (record (insert x B) r) w = toll μ B x z r w := by simp [toll,roundTrip]

@[simp] theorem toll_last (μ : Mesh L) (B : Finset (Site L)) (x : Site L) (r w : Story L) :
    toll μ B x z r (record (travel B r) w) = toll μ B x z r w := by simp [toll,roundTrip]

end Dyson.Entry
