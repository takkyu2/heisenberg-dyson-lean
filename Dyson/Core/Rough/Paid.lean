module
public import Dyson.Core.Rough.Coarse
public import Dyson.Core.Rough.Conditional

@[expose] public section
noncomputable section
namespace Dyson.Core.Rough
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Flight Turns Offset
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {K X Y P U W : M α} {A : Aug α} {f : α → ℝ} {i j : α}
variable {a : Lift α} {B C : Finset α} {p s z q b : ℝ}
variable {L n k r m : ℕ} [NeZero L]
variable {T : Trial α Ω} {J : Experiment T} {V : Tilt J}

open Arch
variable {u l : Strip L} {v w : Lift (Site L)}

def Paid (p : ℝ) (l : Strip L) (v : Lift (Site L)) := ∀ x,
    (2:ℝ)^(v.disp x).natAbs ≤ boostAt Set.univ p l x (v.perm x)

theorem Paid.idle (L : ℕ) [NeZero L] (p : ℝ) : Paid p [] (Dyson.Core.idle (Site L)) := by
  intro x
  simp [boostAt,Dyson.Core.idle]

theorem Paid.follow (hp : 0 ≤ p) (h : Paid p l v) (k : Paid p u w) :
    Paid p (l++u) (Dyson.Core.follow v w) := by
  intro x
  rw [Bridge.boost_append,Matrix.mul_apply]
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Int.natAbs_add_le (v.disp x) (w.disp (v.perm x)))).trans
  rw [pow_add]
  apply (mul_le_mul (h x) (k (v.perm x)) (by positivity) ((boost_major _ hp l).top _ _)).trans
  exact single_le_sum (f:=fun j => boostAt Set.univ p l x j *
    boostAt Set.univ p u j (w.perm (v.perm x)))
    (fun _ _ => mul_nonneg ((boost_major _ hp l).top _ _) ((boost_major _ hp u).top _ _))
    (mem_univ _)

theorem Paid.fire (hp : 0 ≤ p) (e : Edge L) (b : Bool) : Paid p (bitTape e b) (Arc.fire e b) := by
  intro x
  simp only [bitTape,boostAt,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have hd : 1 ≤ surcharge Set.univ p (e,b) x x :=
    (Matrix.one_apply_eq _).ge.trans ((surcharge_major _ hp _ x x).2)
  cases b
  · simpa [Arc.fire,Dyson.Core.idle]
  by_cases he : Equiv.swap e.1 (tip e) x = x
  · have hx : x = e.1 ↔ x = tip e := by
      constructor
      · rintro rfl; rw [Equiv.swap_apply_left] at he; exact he.symm
      · rintro rfl; rw [Equiv.swap_apply_right] at he;exact he.symm
    simpa [Arc.fire,bond,he,hx] using hd
  have ha : ((bond e).disp x).natAbs ≤ 1 := by
    simp only [bond,axis];split_ifs <;> decide
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha).trans
  simp only [pow_one,Arc.fire,ite_true,bond]
  have hh := (hop_swap e x he).1
  rw [surcharge,ite_eq_left (Set.mem_univ _),premium,band,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_ne (Ne.symm he),zero_add,smul_eq_mul,fired,ite_eq_left rfl,Nat.cast_one]
  nlinarith

theorem paid_tour (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (es : List (Edge L))
    (i : (Batch.run hp es).Ω) : Paid p (loop hp es i) ((tour hL hp es).path i) := by
  induction es with
  | nil => exact .idle _ _
  | cons e l ih => exact .follow hp.1 (.fire hp.1 e i.1) (ih i.2)

theorem paid_schedule (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (i : (many L hp n).Ω) : Paid p (tape L hp n i) ((schedule hL hp n).path i) := by
  induction n with
  | zero => exact .idle _ _
  | succ n ih => exact .follow hp.1 (ih i.1) (paid_tour hL hp (sweep L) i.2)

theorem fourth (n : ℕ) : (n:ℝ)^4 ≤ 4096*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ _ n]
    by_cases hn : 8 ≤ n
    · apply le_trans _ (show 2*(n:ℝ)^4 ≤ 4096*(2^n*2) by linarith)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ),
        pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 3,pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 4]
    interval_cases n <;> norm_num

theorem Paid.fourth_sum (hp : 0 ≤ p) (h : Paid p l v) :
    ∑ i, (d v i)^4 ≤ 4096* ∑ y, ∑ i, boostAt Set.univ p l i y := by
  rw [sum_comm (f:=fun y i => boostAt Set.univ p l i y),Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := fourth (v.disp i).natAbs
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Even.pow_abs (show Even 4 by decide)] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((h i).trans
    (single_le_sum (f:=fun y => boostAt Set.univ p l i y)
      (fun j _ => (boost_major _ hp l).top _ _) (mem_univ _))) (by norm_num))

def fourthRate (s : ℝ) := 36 * 4096 * Real.exp (120*s)

theorem mean_fourth (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hn : p*n ≤ s)
    (ht : 120*p ≤ 1) (hz : z ∈ Set.Ico (0:ℝ) 1) (hv : 1 ≤ (1-z)*(L:ℝ)^3) :
    assess (many L hp n).trial z ∅ (fun i B => (schedule hL hp n).value z i B ^2) ≤
      fourthRate s *((L:ℝ)^3)^4 := by
  let t := (many L hp n).trial
  let H (y : Site L) (i : (many L hp n).Ω) (_ : Finset (Site L)) :=
    ∑ x, boostAt Set.univ p (tape L hp n i) x y
  have hq : 1 ≤ (L:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
  have hz' := Set.Ico_subset_Icc_self hz
  apply (average_square _ hz).trans
  let D := 36*((L:ℝ)^3)^2*(L:ℝ)^3
  have hD : 0 ≤ D := by unfold D;positivity
  apply le_trans (b:=assess t z ∅ (fun i B => D*(4096*∑ y, H y i B)))
  · refine assess_mono _ _ hz' fun i B _ => ?_
    have h := raw_bound hz hq hv ((schedule hL hp n).path i) B
    rw [volume,Nat.cast_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((paid_schedule hL hp n i).fourth_sum hp.1) hD)
  rw [assess_scale,assess_scale,assess_sum t z ∅ univ H]
  have he (y) : assess t z ∅ (H y) ≤ Real.exp (120*s) := by
    obtain ⟨ha,hb⟩ := tape_ok L hp n
    apply ((ha.boost_col hp ht Set.univ hb y).limit.assess_le hz' ∅).trans
    exact Real.exp_le_exp.mpr (by linarith)
  have hh := sum_le_sum (s:=univ) fun y _ => he y
  rw [sum_const,card_univ,nsmul_eq_mul,volume,Nat.cast_pow] at hh
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 4096)) hD).trans
  unfold fourthRate D
  exact le_of_eq (by ring)

end Dyson.Core.Rough
