module
public import Dyson.Core.Multiplet

/-! Recover J and the uniformity of its magnetic levels from finite
support and the exact ladder recurrence. No irreducibility or simple
spectrum hypothesis is required. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Angular
open Quantum

def radius (r : ℝ) := (Real.sqrt (1+4*r)-1)/2

theorem radius_of_spin {J : ℝ} (h : 0 ≤ J) : radius (J*(J+1)) = J := by
  rw [radius, show 1+4*(J*(J+1)) = (2*J+1)^2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ 2*J+1)]
  ring

private theorem first_change (f : ℕ → ℝ) (k : ℕ) (h : f k ≠ f 0) :
    ∃ n, (∀ i, i ≤ n → f i = f 0) ∧ f (n+1) ≠ f n := by
  have hu : ∃ i, f i ≠ f 0 := ⟨k,h⟩
  generalize he : Nat.find hu = t
  cases t with
  | zero => exact False.elim (Nat.find_spec hu (by rw [he]))
  | succ n =>
    have hh : ∀ i, i ≤ n → f i = f 0 := fun i hi =>
      not_not.mp (Nat.find_min hu (show i < Nat.find hu by omega))
    exact ⟨n,hh,fun hn => Nat.find_spec hu (by rw [he, hn, hh n le_rfl])⟩

theorem ladder_end {r B : ℝ} {w : ℝ → ℝ} (h : ∀ q, r = q*(q+1) ∨ w q = w (q+1))
    (hb : ∀ q, B < q → w q = 0) {q : ℝ} (hq : w q ≠ 0) :
    ∃ n : ℕ, r = (q+n)*(q+n+1) ∧ ∀ i : ℕ, i ≤ n → w (q+i) = w q := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B-q)
  have he : w (q+k) ≠ w (q+((0:ℕ):ℝ)) := by
    rw [hb _ (by linarith), Nat.cast_zero, add_zero]
    exact Ne.symm hq
  obtain ⟨n,hn,ht⟩ := first_change (fun i => w (q+i)) k he
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at hn ht
  exact ⟨n,(h _).resolve_right (Ne.symm ht),hn⟩

theorem ladder_classification {r B : ℝ} {w : ℝ → ℝ}
    (h : ∀ q, r = q*(q+1) ∨ w q = w (q+1)) (hb : ∀ q, B < |q| → w q = 0)
    {q : ℝ} (hq : w q ≠ 0) :
    0 ≤ radius r ∧ r = radius r * (radius r + 1) ∧
    (∃ n : ℕ, q+n = radius r ∧ ∀ i : ℕ, i ≤ n → w (q+i) = w q) ∧
    (∃ n : ℕ, -q+n = radius r ∧ ∀ i : ℕ, i ≤ n → w (q-i) = w q) := by
  have h' (a : ℝ) : r = a*(a+1) ∨ w (-a) = w (-(a+1)) := by
    have he := h (-(a+1))
    rw [show -(a+1)+1 = -a by ring, show -(a+1)*(-a) = a*(a+1) by ring] at he
    exact he.imp_right Eq.symm
  obtain ⟨n,hn,hu⟩ := ladder_end h (fun x hx => hb x (lt_of_lt_of_le hx (le_abs_self _))) hq
  obtain ⟨k,hk,hd⟩ := ladder_end (B := B) (w := fun a => w (-a)) h'
    (fun x hx => hb (-x) (by rw [abs_neg]; exact hx.trans_le (le_abs_self _)))
    (q := -q) (by simpa)
  have he : q+n = -q+k := by
    have hz : ((q+n)-(-q+k)) * ((q+n)+(-q+k)+1) = 0 := by linarith
    have hp : 0 < (q+n)+(-q+k)+1 := by
      rw [show q+n+(-q+k)+1 = (n:ℝ)+k+1 by ring]; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')
  have hp : 0 ≤ q+n := by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hr : radius r = q+n := by rw [hn, radius_of_spin hp]
  rw [hr]
  refine ⟨hp,hn,⟨n,rfl,hu⟩,⟨k,he.symm,?_⟩⟩
  intro i hi
  simpa only [neg_neg, neg_add, sub_eq_add_neg] using hd i hi

variable (L : ℕ) [NeZero L]

theorem joint_bound (s r q : ℝ) (hb : (L:ℝ)^3 / 2 < |q|) : joint L s r q = 0 := by
  apply sector_off
  intro he
  obtain ⟨σ,_,hσ⟩ := Finset.mem_image.mp he
  subst q
  exact not_lt_of_ge (by simpa only [volume,Nat.cast_pow] using mag_bound σ) hb

theorem joint_support (s r q : ℝ) (hq : joint L s r q ≠ 0) :
    |q| ≤ radius r ∧ radius r ≤ (L:ℝ)^3 / 2 ∧ r = radius r * (radius r+1) ∧
      joint L s r (radius r) = joint L s r q := by
  obtain ⟨_,he,⟨n,hn,hu⟩,⟨k,hk,_⟩⟩ :=
    ladder_classification (joint_shift L s r) (joint_bound L s r) hq
  have ht : joint L s r (radius r) = joint L s r q := hn ▸ hu n le_rfl
  refine ⟨abs_le.mpr ⟨?_,?_⟩,le_of_not_gt (fun h => ?_),he,ht⟩
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact hq (ht.symm.trans (joint_bound L s r _ (h.trans_le (le_abs_self _))))

theorem joint_uniform (s r q : ℝ) (hq : joint L s r q ≠ 0) :
    ∃ N : ℕ, (N:ℝ) = 2*radius r ∧
      ∀ i : ℕ, i ≤ N → joint L s r (radius r - i) = joint L s r (radius r) := by
  have ht := (joint_support L s r q hq).2.2.2
  obtain ⟨_,_,_,⟨N,hN,hu⟩⟩ := ladder_classification (joint_shift L s r)
    (joint_bound L s r) (show joint L s r (radius r) ≠ 0 by rw [ht]; exact hq)
  exact ⟨N, by linarith, hu⟩

theorem joint_top_mem (s r q : ℝ) (hq : joint L s r q ≠ 0) :
    radius r ∈ values (mag (α := Site L)) := by
  by_contra hn
  exact hq ((joint_support L s r q hq).2.2.2.symm.trans (sector_off _ _ hn))

end Dyson.Core.Angular
