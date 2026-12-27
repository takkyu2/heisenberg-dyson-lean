module
public import Dyson.Core.LoopField
public import Dyson.Core.Magnetization

/-! An exponential upper tail for magnetization and a uniform volume
upper tail for the total length in cycles of length at least r. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Filter Topology

def prob {X : Type} (w : X → ℝ) (E : Set X) := ∑' x, E.indicator w x

theorem exp_tail {X : Type} {w f : X → ℝ} {a b : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) (he : HasSum (fun x => w x * f x) (Real.exp a))
    {E : Set X} (h : ∀ x ∈ E, Real.exp b ≤ f x) : prob w E ≤ Real.exp (a-b) := by
  have hsum := he.div_const (Real.exp b)
  rw [← Real.exp_sub] at hsum
  have hn : ∀ x, 0 ≤ E.indicator w x := Set.indicator_nonneg (fun x _ => hw x)
  have hd : ∀ x, E.indicator w x ≤ w x * f x / Real.exp b := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, le_div_iff₀ (Real.exp_pos b)]
      exact mul_le_mul_of_nonneg_left (h x hx) (hw x)
    · rw [Set.indicator_of_notMem hx]
      exact div_nonneg (mul_nonneg (hw _) (hf _)) (Real.exp_pos b).le
  exact ((Summable.of_nonneg_of_le hn hd hsum.summable).tsum_le_tsum hd hsum.summable).trans_eq
    hsum.tsum_eq

variable {α : Type} [Fintype α] {L : ℕ} [NeZero L] {s : ℝ}

def long (r j : ℕ) : ℝ := if r ≤ j then j else 0

def longLength (r : ℕ) (a : Lift α) := ∑ c, long r (length a c)
def longMass (r : ℕ) (a : Lift α) := longLength r a / Fintype.card α

theorem long_bounds (r : ℕ) (a : Lift α) :
    0 ≤ longLength r a ∧ longLength r a ≤ Fintype.card α := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => by unfold long; split <;> positivity)
  · rw [← length_sum a, Nat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => by unfold long; split <;> simp)

theorem long_factor (h : ℝ) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    Real.exp (h/2 * long r j - Real.log 2 / r * j) ≤ factor h j := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hpos : 0 < (r:ℝ) := by exact_mod_cast hr
  by_cases hj : r ≤ j
  · have hm : Real.log 2 ≤ Real.log 2 / r * j := by
      exact (div_mul_cancel₀ _ hpos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (div_pos hlog hpos).le)
    calc
      _ ≤ Real.exp (h*j/2 - Real.log 2) := by
        rw [Real.exp_le_exp, long, ite_eq_left hj]; linarith
      _ ≤ _ := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2), factor]
        linarith [Real.exp_pos (-(h*j/2))]
  · refine le_trans ?_ (factor_ge h j)
    rw [Real.exp_le_one_iff, long, ite_eq_right hj, mul_zero, zero_sub, neg_nonpos]
    positivity

theorem loopField_long (h : ℝ) {r : ℕ} (hr : 0 < r) (a : Lift α) :
    Real.exp (h/2 * longLength r a - Real.log 2 / r * Fintype.card α) ≤ loopField h a := by
  rw [longLength, ← length_sum a, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun _ _ => long_factor h hr _)

def spinUpper (L : ℕ) [NeZero L] (s ε : ℝ) :=
  prob (spinLaw (L := L) s 0) {σ | (m s + ε)*(L:ℝ)^3 < mag σ}

def massUpper (L : ℕ) [NeZero L] (s ε : ℝ) (r : ℕ) :=
  prob (law (bond (L := L)) s) {ω | 2*m s + ε < longMass r (run bond ω)}

theorem spin_upper (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n in atTop, spinUpper (side n) s ε ≤ Real.exp (-c*(side n:ℝ)^3) := by
  obtain ⟨h,hp,_,he⟩ := tilt_cutoff hs (show 0 < ε/2 by positivity)
  refine ⟨h*ε/2,by positivity,?_⟩
  filter_upwards [he] with n hn
  let L := side n
  refine (exp_tail (fun σ => (spinLaw_pos hs 0 σ).le) (fun _ => (Real.exp_pos _).le)
    (spin_field_sum (L := L) hs h) (b := h*((m s+ε)*(L:ℝ)^3))
    (E := {σ | (m s+ε)*(L:ℝ)^3 < mag σ}) (fun _ hσ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hσ) hp.le))).trans ?_
  rw [Real.exp_le_exp]
  change phiL L s h * (L:ℝ)^3 - _ ≤ -(h*ε/2)*(L:ℝ)^3
  have ha : phiL L s h < h*(m s+ε/2) := hn
  linarith [mul_lt_mul_of_pos_right ha (volume_pos L)]

theorem mass_upper (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ᶠ n in atTop, ∀ r ≥ r₀,
      massUpper (side n) s ε r ≤ Real.exp (-c*(side n:ℝ)^3) := by
  obtain ⟨h,hp,_,he⟩ := tilt_cutoff hs (show 0 < ε/8 by positivity)
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt (Real.log 2 / (h*ε/8))
  have hpos : 0 < (r₀:ℝ) := lt_trans (div_pos (Real.log_pos (by norm_num)) (by positivity)) hr₀
  have hh : 0 < r₀ := by exact_mod_cast hpos
  refine ⟨h*ε/4,by positivity,r₀,hh,?_⟩
  filter_upwards [he] with n hn
  intro r hr
  let L := side n
  have hr' := lt_of_lt_of_le hh hr
  have hrp : 0 < (r:ℝ) := by exact_mod_cast hr'
  have hlog : Real.log 2 / r ≤ h*ε/8 := by
    rw [div_le_iff₀ hrp, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < h*ε/8)).mp
      (hr₀.le.trans (Nat.cast_le.mpr hr))
  refine (exp_tail (law_nonneg bond hs) (fun ω => zero_le_one.trans (loopField_ge _ _))
    (loopField_sum (L := L) hs h) (b := (h*(m s+ε/2)-Real.log 2/r)*(L:ℝ)^3)
    (E := {ω | 2*m s+ε < longMass r (run bond ω)}) ?_).trans ?_
  · intro ω hω
    apply le_trans _ (loopField_long h hr' _)
    change 2*m s+ε < longLength r (run bond ω) / Fintype.card (Site L) at hω
    rw [volume, Nat.cast_pow, lt_div_iff₀ (volume_pos L)] at hω
    rw [Real.exp_le_exp, volume, Nat.cast_pow]
    linarith [mul_lt_mul_of_pos_left hω hp]
  · rw [Real.exp_le_exp]
    change phiL L s h * (L:ℝ)^3 - _ ≤ -(h*ε/4)*(L:ℝ)^3
    have ha : phiL L s h < h*(m s+ε/8) := hn
    linarith [mul_lt_mul_of_pos_right ha (volume_pos L),mul_le_mul_of_nonneg_right hlog
      (volume_pos L).le]

end Dyson.Core
