module
public import Dyson.Core.Sweeps.Estimate

/-! A packing scale at which all separated tests of a prescribed
cardinality are sparse. It can be chosen before the volume. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Finset Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L r n K N : ℕ} [NeZero L] {a b z p : ℝ}

def spacing (K : ℕ) := 2*(2:ℕ)^(64*K)

def separated (L : ℕ) (K : ℕ) : Neighbours (Site L) where
  around i := ball i (spacing K)
  refl _ := Near.self _ _
  symm _ _ h := Near.symm h
  size := (2*spacing K+1)^3
  bound _ := ball_bound _ _

omit [NeZero L] in
theorem apart_sparse {S : Finset (Site L)} (h : (separated L K).apart S)
    (hc : S.card = K) : Sparse S := by
  intro x j
  by_cases hj : j ≤ 64*K
  · have ha : (S ∩ ball x (2^j)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi l hl
      obtain ⟨hi,hi'⟩ := mem_inter.mp hi
      obtain ⟨hl,hl'⟩ := mem_inter.mp hl
      have he := (Near.symm hl').trans (show Near x i (2^j) from hi')
      apply h _ hi _ hl
      exact he.mono (by unfold spacing; rw [← two_mul]; exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) hj))
    exact ha.trans (by exact Nat.succ_le_of_lt (by positivity))
  · have he : K ≤ j/64 := by omega
    have ht : K < (2:ℕ)^K := Nat.lt_two_pow_self
    have hh := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) he
    exact (card_le_card inter_subset_left).trans (by rw [hc]; omega)

def gap (L : ℕ) [NeZero L] (a : ℝ) := 64/(a * Fintype.card (Site L))

def cut (L : ℕ) [NeZero L] (a : ℝ) := ⌊4*a*Fintype.card (Site L)⌋₊

def inflated (a : ℝ) := Real.exp 512 * a

def endPoint (L : ℕ) [NeZero L] (a : ℝ) (K : ℕ) := 1-gap L a * K

structure Wide (L : ℕ) [NeZero L] (a : ℝ) (K : ℕ) : Prop where
  range : a ∈ Set.Ioc (0:ℝ) 1
  length : 0 < K
  cap : 4*cut L a ≤ Fintype.card (Site L)
  pack : 2*a*Fintype.card (Site L) + K*((separated L K).size:ℝ) ≤ cut L a
  moving : gap L a * (12*L:ℕ) ≤ 1/2

theorem gap_pos (L : ℕ) [NeZero L] (ha : 0 < a) : 0 < gap L a := by
  unfold gap; positivity

theorem end_le (L K : ℕ) [NeZero L] (ha : 0 < a) : endPoint L a K ≤ 1 :=
  sub_le_self _ (mul_nonneg (gap_pos _ ha).le (Nat.cast_nonneg _))

theorem end_lt (L : ℕ) [NeZero L] (ha : 0 < a) (hK : 0 < K) : endPoint L a K < 1 :=
  sub_lt_self _ (mul_pos (gap_pos _ ha) (Nat.cast_pos.mpr hK))

theorem cut_inflation (L : ℕ) [NeZero L] (ha : 0 < a) :
    Real.exp (2*gap L a*cut L a) * a ≤ inflated a := by
  apply mul_le_mul_of_nonneg_right _ ha.le
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left
    (Nat.floor_le (show 0 ≤ 4*a*Fintype.card (Site L) by positivity))
    (show 0 ≤ 2*gap L a by have := gap_pos L ha; positivity)
  refine he.trans_eq ?_
  unfold gap
  field_simp
  ring

theorem mode_le (ha : 0 < a) (hz : z < 1) (h : gap L a * K ≤ 1-z) :
    modeTerm L K z ≤ a/8 := by
  have hv : 0 < (Fintype.card (Site L):ℝ) := by positivity
  rw [gap,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  rw [modeTerm,div_le_iff₀ (mul_pos (sub_pos.mpr hz) hv)]
  linarith

def ask (d : Circuit L) (P : Finset (Site L)) (h : P.Nonempty) : Query (Site L) :=
  ⟨d.Ω,d.trial,P,h⟩

def tests (L N : ℕ) [NeZero L] (p : ℝ) : Set (Query (Site L)) :=
  {q | ∃ d : Circuit L, Built p N d ∧ ∃ P, ∃ h : P.Nonempty, Sparse P ∧ q = ask d P h}

theorem member {d : Circuit L} (h : Built p N d) {P : Finset (Site L)} (hP : P.Nonempty)
    (hs : Sparse P) : ask d P hP ∈ tests L N p := ⟨d,h,P,hP,hs,rfl⟩

end Dyson.Core.Dilute
