module
public import Dyson.Core.Refresh.Weigh

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

open Pass Network
variable {i j : Site L}

def dice (p : ℝ) : (Bits ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := avg (fun _ => p)
  map_add' := avg_add _
  map_smul' := avg_scale _

theorem dice_eq (p : ℝ) (f : Bits ι → ℝ) : dice p f = avg (fun _ => p) f := rfl
theorem dice_const (p a : ℝ) : dice (ι:=ι) p (fun _ => a) = a := avg_const _ _

theorem dice_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : Bits ι → ℝ} (h : ∀ i, f i ≤ g i) :
    dice p f ≤ dice p g := avg_mono (fun _ => hp) h

theorem dice_square (hp : p ∈ Set.Icc (0:ℝ) 1) (f : Bits ι → ℝ) :
    dice p f ^ 2 ≤ dice p (fun i => f i ^ 2) := by
  let a := dice p f
  have h : dice p (ι:=ι) (fun _ => 0) ≤ dice p ((fun i => f i ^ 2) - (2*a) • f +
      (fun _ => a^2)) := dice_mono hp fun i => by
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [sq_nonneg (f i-a)]
  rw [map_add,map_sub,map_smul,dice_const,dice_const,smul_eq_mul] at h
  unfold a at h
  linarith

theorem dice_sum (p : ℝ) (F : α → Bits ι → ℝ) :
    dice p (fun y => ∑ i, F i y) = ∑ i, dice p (F i) := avg_sum _ _ _

def jump (x : Page L n) (B : Finset (Site L)) (y : Page L n) := (mix B x y).perm
def delta (x : Page L n) (B : Finset (Site L)) (i : Site L) (y : Page L n) :=
  step (mix B x y) B i

def P (p : ℝ) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) (i : Site L) :=
  dice p fun y => g (jump x B y i)

theorem mix_forward (B : Finset (Site L)) (x y : Page L n) :
    forward (mix B x y) B = forward (play (logbook x)) B := by
  rw [mix,forward_play,stop_renew,forward_play]

theorem mem_jump (hc : Revelation.Closed (play (logbook x)) B) (y : Page L n) (i : Site L) :
    jump x B y i ∈ B ↔ i ∈ B := by
  have he : forward (mix B x y) B = B := (mix_forward B x y).trans hc
  have hv := mem_forward (a:=mix B x y) (B:=B) (i:=i)
  rw [he] at hv; exact hv

theorem forward_panel (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Page L n) (B : Finset (Site L)) :
    Submarkov (kernel (panel p x B)) := by
  have he (i j) : kernel (panel p x B) i j =
      dice p fun y => kernel (raw (mix B x y) B) i j := rfl
  constructor
  · intro i j
    rw [he]
    apply (dice_const (ι:=Fin n × Edge L) p 0).symm.le.trans
    exact dice_mono hp fun y => by rw [raw_row];split_ifs <;> simp
  intro i
  simp only [he]
  rw [← dice_sum p (fun j y => kernel (raw (mix B x y) B) i j)]
  apply le_trans _ (dice_const (ι:=Fin n × Edge L) p 1).le
  exact dice_mono hp fun y => by
    simp only [raw_row,Finset.sum_ite_eq,mem_univ,ite_true]; split <;> norm_num

theorem conserve (p : ℝ) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) :
    ∑ i, P p x B g i = ∑ i, g i := by
  unfold P
  rw [← dice_sum p (fun i y => g (jump x B y i))]
  simp only [Equiv.sum_comp,dice_const]

end Dyson.Core.Refresh
