module
public import Dyson.Core.Squares.Side
public import Dyson.Core.Squares.Exchange

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

def reward (B R : ℕ) [NeZero B] [NeZero R] : Ham :=
  (1/4:ℝ) • idV - mainTerm B - loadFactor B • tax R

theorem F4 (B R : ℕ) [NeZero B] [NeZero R] :
    Cone (reward B R + loadFactor B • links) := by
  have he := (axial B).add ((lateral R).scale (load_pos B).le)
  have ht : links = (6:ℝ) • idV - (energy sx + energy sy + energy sz) := by
    rw [all_energy,sub_sub_cancel]
  rw [ht,reward]
  convert he using 1
  module

variable {n : Size} {G : Op (Site n.val)} {T : Two}

theorem h_square {α : Type} [Fintype α] [DecidableEq α] {A : Mat α} (ha : A.IsHermitian) :
    (A^2).IsHermitian := ha.pow _

theorem plus_h (R : ℕ) [NeZero R] (ht : Axis T) (i : Fin 3) (n : Size) :
    (plus R T i n).IsHermitian :=
  hermitian_sum _ (fun x => h_square ((window_h ht R x).add (window_h ht R _)))

theorem tax_h (R : ℕ) [NeZero R] (n : Size) : (tax R n).IsHermitian := by
  simp only [tax,Finset.sum_apply,Pi.add_apply]
  exact hermitian_sum _ (fun i => (plus_h _ axis_x i n).add (plus_h _ axis_y i n))

theorem reward_h (B R : ℕ) [NeZero B] [NeZero R] (n : Size) : (reward B R n).IsHermitian := by
  simp only [reward,Pi.sub_apply,Pi.smul_apply,idV,mainTerm,scatter]
  exact (((isHermitian_one.smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)).sub
    (hermitian_sum _ (fun x => h_square (window_h axis_z B x)))).sub
    ((tax_h _ _).smul (IsSelfAdjoint.all _))

theorem plus_mean (hg : State G) (ht : Axis T) (R : ℕ) [NeZero R] (i : Fin 3) :
    0 ≤ avg G (plus R T i n) ∧ avg G (plus R T i n) ≤ 4 * avg G (scatter R T n.val) := by
  rw [plus,map_sum]
  have hv (x : Site n.val) := window_h ht R x
  refine ⟨sum_nonneg (fun x _ => hg.square ((hv x).add (hv _))),?_⟩
  have hu (x : Site n.val) : avg G (pairWindow R T i x ^ 2) ≤
      2 * (avg G (window R T x ^ 2) + avg G (window R T (x+unitStep n.val i)^2)) := by
    let A := window R T x
    let D := window R T (x+unitStep n.val i)
    have he : (A+D)^2 = (2:ℝ) • (A^2+D^2) - (A-D)^2 := by
      rw [two_smul ℝ]; noncomm_ring
    rw [pairWindow,he,map_sub,map_smul,map_add,smul_eq_mul]
    exact sub_le_self _ (hg.square ((hv x).sub (hv _)))
  refine (sum_le_sum fun x _ => hu x).trans_eq ?_
  have ht' := Equiv.sum_comp (Equiv.addRight (unitStep n.val i))
    (fun x => avg G (window R T x ^ 2))
  simp only [Equiv.coe_addRight] at ht'
  rw [← Finset.mul_sum,sum_add_distrib,ht',scatter,map_sum]; ring

theorem tax_mean (hg : State G) (R : ℕ) [NeZero R] :
    0 ≤ avg G (tax R n) ∧ avg G (tax R n) ≤ 12 * avg G (Windows.transverse R n.val) := by
  simp only [tax,Finset.sum_apply,Pi.add_apply,map_sum,map_add,Windows.transverse]
  have hx := plus_mean hg axis_x R
  have hy := plus_mean hg axis_y R
  exact ⟨sum_nonneg fun i _ => add_nonneg (hx i).1 (hy i).1,
    (sum_le_sum fun i _ => add_le_add (hx i).2 (hy i).2).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num; ring)⟩

end Dyson.Core.Squares
