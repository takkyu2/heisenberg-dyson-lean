module
public import Dyson.Core.Refresh.Routes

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

variable {i j : Site L}

theorem dice_mul (p c : ℝ) (F : Bits ι → ℝ) :
    dice p (fun y => F y * c) = dice p F * c := by
  simp only [dice_eq,avg,Finset.sum_mul,mul_assoc]

theorem transport (p : ℝ) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) (i : Site L) :
    (kernel (panel p x B) *ᵥ g) i = if i ∈ B then 0 else P p x B g i := by
  have h (j) : kernel (panel p x B) i j =
      dice p fun y => kernel (raw (mix B x y) B) i j := rfl
  simp only [mulVec,dotProduct,h,← dice_mul]
  rw [← dice_sum p (fun j y => kernel (raw (mix B x y) B) i j * g j)]
  change dice p (fun y => (kernel (raw (mix B x y) B) *ᵥ g) i) = _
  simp only [raw_mul]
  split
  next => simp [dice_const]
  rfl

abbrev PathFn (L n : ℕ) := Site L → Page L n → ℝ

def tally (p : ℝ) : PathFn L n →ₗ[ℝ] ℝ where
  toFun F := ∑ i, dice p (F i)
  map_add' _ _ := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]

theorem tally_eq (p : ℝ) (F : PathFn L n) : tally p F = ∑ i, dice p (F i) := rfl

theorem tally_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {F G : PathFn L n}
    (h : ∀ i y, F i y ≤ G i y) : tally p F ≤ tally p G :=
  sum_le_sum fun i _ => dice_mono hp (h i)

theorem tally_jump (p : ℝ) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) :
    tally p (fun i y => g (jump x B y i)) = ∑ i, g i := conserve p x B g

theorem tally_init (p : ℝ) (g : Site L → ℝ) :
    tally (n:=n) p (fun i _ => g i) = ∑ i, g i := by simp only [tally_eq,dice_const]

def F (p z : ℝ) (x : Page L n) (B : Finset (Site L)) := potential z (panel p x B)

theorem discounted (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (x : Page L n) (B : Finset (Site L)) (i : Site L) :
    F p z x B i = dice p (delta x B i) +
      z * (if i ∈ B then 0 else P p x B (F p z x B) i) := by
  have hb := congrFun (bellman hz (forward_panel hp x B)) i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,transport,sub_eq_iff_eq_add] at hb
  exact hb

theorem F_zero (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (x : Page L n) (hi : i ∈ B) : F p z x B i = 0 := by
  rw [discounted hp hz]
  rw [show delta x B i = fun _ => 0 by funext y;simp [delta,Arc.step,hi]]
  simp [hi,dice_const]

theorem harmonic (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) (i : Site L) :
    F p z x B i = dice p (delta x B i) + z * P p x B (F p z x B) i := by
  conv => lhs; rw [discounted hp hz]
  split
  next hi =>
    have he (y) : F p z x B (jump x B y i) = 0 :=
      F_zero hp hz _ ((mem_jump hc _ _).mpr hi)
    simp only [P,he,dice_const]
  rfl

end Dyson.Core.Refresh
