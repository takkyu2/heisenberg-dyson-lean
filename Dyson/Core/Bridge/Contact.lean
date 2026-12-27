module
public import Dyson.Core.Bridge.Quiet

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

variable {l u v : Strip L} {g : Edge L × Bool} {n r : ℕ}

theorem along (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p ≤ 1/2) (hne : e.1 ≠ tip e)
    (hx : e.1 ∉ B) (hy : tip e ∉ B)
    (hs : still e.1 l) (ht : still (tip e) l) :
    pairCost p l e.1 (tip e) * p * (edges l).count e ≤ carry p B l e.1 (tip e) := by
  induction l generalizing B with
  | nil => simp [edges,carry,hne]
  | cons g l ih =>
    let X := act p B g
    let A := carry p (advance B g) l
    have hx' : ∀ i j, 0 ≤ X i j := ((pick_env hp g.1.1 (tip g.1)).flow B g.2).forward.nonneg
    have ha : ∀ i j, 0 ≤ A i j := (carry_flow hp _ _).forward.nonneg
    let f := fun j => X e.1 j * A j (tip e)
    have hh : f e.1 + f (tip e) ≤ carry p B (g::l) e.1 (tip e) := by
      have hh := sum_le_sum_of_subset_of_nonneg (s := {e.1,tip e}) (subset_univ _)
        (f := f) (fun i _ _ => mul_nonneg (hx' _ _) (ha _ _))
      rw [sum_insert (by simp [hne]),sum_singleton] at hh
      exact hh
    apply le_trans _ hh
    have hm : Real.exp (-2*p*(ends g.1 e.1 + ends g.1 (tip e))) ≤ X e.1 e.1 := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (hs.gate hp.1 hp' B)
      exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (ends_pos _ _))
        (by have := hp.1; linarith)
    have h1 : pairCost p (g::l) e.1 (tip e) * p * (edges l).count e ≤ f e.1 := by
      rw [pair_append,mul_assoc (Real.exp _) (pairCost _ _ _ _) p,mul_assoc]
      exact mul_le_mul hm (ih (hs.free hx) (ht.free hy) hs.tail ht.tail)
        (by have := hp.1; unfold pairCost; positivity) (hx' _ _)
    rw [show edges (g::l) = g.1::edges l from rfl,List.count_cons,Nat.cast_add,mul_add]
    refine add_le_add h1 ?_
    by_cases he : g.1 = e
    · have hv : pairCost p (g::l) e.1 (tip e) ≤ A (tip e) (tip e) := by
        apply le_trans _ (ht.tail.stay hp.1 hp' _)
        apply (pair_le hp.1 _ _ _).trans
        apply Real.exp_le_exp.mpr
        rw [show edges (g::l) = g.1::edges l from rfl,degree_cons]
        exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (degree_pos _ _))
          (by have := hp.1; linarith)
      simp only [he,beq_self_eq_true,↓reduceIte,Nat.cast_one,mul_one]
      rw [mul_comm]
      have hg : p ≤ X e.1 (tip e) := by
        rw [show X = act p B (e,g.2) by unfold X; rw [← he]]
        exact turn hp hx hy _
      exact mul_le_mul hg hv (Real.exp_pos _).le (hx' _ _)
    simp [he]
    exact mul_nonneg (hx' _ _) (ha _ _)

theorem count_rounds (e : Edge L) (n : ℕ) : (rounds L n).count e = n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,List.count_append,ih]
    have hc : (sweep L).count e = 1 := by
      exact List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [sweep])
    rw [hc]

def openFloor (s b : ℝ) := floorAt s * b

theorem contact (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p ≤ 1/2) {b : ℝ}
    (hs : p*n ≤ s) (hb : b ≤ p*n) (hb' : b ≤ 1) (he : edges l = rounds L n)
    (hne : e.1 ≠ tip e) (hx : e.1 ∉ B) (hy : tip e ∉ B)
    (hi : still e.1 l) (hj : still (tip e) l) :
    openFloor s b ≤ carry p B l e.1 (tip e) ∧ openFloor s b ≤ carry p B l (tip e) (tip e) := by
  have hh : floorAt s ≤ pairCost p l e.1 (tip e) := by
    apply Real.exp_le_exp.mpr
    rw [he,deg_rounds,deg_rounds]; nlinarith [hp.1,mul_nonneg hp.1 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  constructor
  · refine le_trans ?_ (along hp hp' hne hx hy hi hj)
    rw [he,count_rounds,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (floor_pos _).le).trans
      (mul_le_mul_of_nonneg_right hh (mul_nonneg hp.1 (Nat.cast_nonneg _)))
  · exact (mul_le_of_le_one_right (floor_pos _).le hb').trans
      (hh.trans ((pair_le hp.1 _ _ _).trans (hj.stay hp.1 hp' B)))

end Dyson.Core.Bridge
