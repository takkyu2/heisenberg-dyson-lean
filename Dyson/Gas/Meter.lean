module
public import Dyson.Gas.Two

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

open Collision (Test evolve entry)
theorem couple_meter (μ : Mesh L) (x : Site L) (hn : reduce L p ≠ reduce L q) (hj : j ≤ 2) :
    couple μ x (meter j) p q ≤ (1+120*μ.d)*meter j p q := by
  rw [couple,μ.pair (show x+reduce L p ≠ x+reduce L q from fun h => hn (add_left_cancel h))
    (fun a b => meter j (p+a) (q+b))]
  have he := meter_nn j p q
  simp only [add_zero]
  apply le_trans _ (le_of_eq (show meter j p q + μ.d*∑ _ ∈ dirs, (20*meter j p q) =
    (1+120*μ.d)*meter j p q by rw [sum_const,nsmul_eq_mul,Cubic.dirs_card];push_cast;ring))
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ μ.nn
  apply sum_le_sum;intro v hv
  have hp : rad v ≤ 1 := (rad_one hv).le
  have hm : rad (-v) ≤ 1 := by rwa [rad_neg]
  have hz : rad 0 ≤ 1 := by simp
  unfold double; simp only [add_zero]
  split
  · linarith only [he,meter_add (p:=p) (q:=q) hj hp hm]
  have h₁ := meter_add (p:=p) (q:=q) hj hp hz
  have h₂ := meter_add (p:=p) (q:=q) hj hz hm
  simp only [add_zero] at h₁ h₂
  linarith only [h₁,h₂,he]

theorem evolve_meter (μ : Mesh L) (p q : Cubic.Site) (hj : j ≤ 2) :
    evolve μ.d (meter j) p q ≤ (1+120*μ.d)*meter j p q := by
  rw [evolve,Cubic.twoTag]
  have he := meter_nn j p q
  apply le_trans _ (le_of_eq (show meter j p q + μ.d*∑ _ ∈ dirs, (20*meter j p q) =
    (1+120*μ.d)*meter j p q by rw [sum_const,nsmul_eq_mul,Cubic.dirs_card];push_cast;ring))
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ μ.nn
  apply sum_le_sum;intro v hv
  have hp : rad v ≤ 1 := (rad_one hv).le
  have hm : rad (-v) ≤ 1 := by rwa [rad_neg]
  have hz : rad 0 ≤ 1 := by simp
  split
  · have hh : meter j q p = meter j p q := by unfold meter size;rw [add_right_comm]
    linarith
  have h₁ := meter_add (p:=p) (q:=q) hj hp hz
  have h₂ := meter_add (p:=p) (q:=q) hj hz hm
  simp only [add_zero,← sub_eq_add_neg] at h₁ h₂
  linarith only [h₁,h₂,he]

def payment (d : ℝ) (n : ℕ) (C : ℝ) := C*(1+120*d)^n

theorem payment_nn (μ : Mesh L) (n : ℕ) (hc : 0 ≤ C) : 0 ≤ payment μ.d n C := by
  have := μ.hd;unfold payment;positivity

theorem couple_bound {f : Test} (μ : Mesh L) (x : Site L) (hn : reduce L p ≠ reduce L q)
    (hj : j ≤ 2) (hc : 0 ≤ C)
    (h : ∀ p q, reduce L p ≠ reduce L q → |f p q| ≤ C*meter j p q) :
    |couple μ x f p q| ≤ C*(1+120*μ.d)*meter j p q := by
  rw [couple]
  apply (μ.atom.abs_le _).trans
  apply le_trans (b:=C*couple μ x (meter j) p q)
  · rw [couple,← Avg.scale]
    exact μ.atom.mono fun c => h _ _ (couple_lands μ x c hn)
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (couple_meter μ x hn hj) hc

theorem many_bound (μ : Mesh L) (x : Site L) (he : Collision.Both e) (k : Wave) (n : ℕ)
    (hn : reduce L p ≠ reduce L q) :
    |runTwo μ x n (entry e k) p q| ≤ payment μ.d n 8*meter 1 p q := by
  induction n generalizing p q with
  | zero =>
    simpa only [runTwo,Mesh.run_zero,disp,add_zero,payment,pow_zero,mul_one,meter,pow_one]
      using size_entry he p q k
  | succ n ih =>
    rw [runTwo_next,show payment μ.d (n+1) 8 = payment μ.d n 8*(1+120*μ.d)
        by rw [payment,payment,pow_succ,mul_assoc]]
    exact couple_bound μ x hn (by decide) (payment_nn μ n (by norm_num)) fun _ _ => ih

end Dyson.Gas
