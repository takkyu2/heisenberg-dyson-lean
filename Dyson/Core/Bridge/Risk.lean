module
public import Dyson.Core.Bridge.Probability

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}


theorem Tests.signed (h : Tests a₀ z p d t w ρ) (hl : ((2:ℕ)^n)^128 ≤ L) (x : Site L) :
    prob a₀ z (fun r B => Signed B p d (t r) (w r) n x) ≤
      ((tax d:ℝ)*ρ^27)^(2^n) := by
  let S := (book d n x).filter (Tally d n)
  let Y := fun G r B => ValidTicket B p d (t r) (w r) G
  refine (prob_union h.field S Y ?_).trans ?_
  · rintro r B ⟨G,hg,_,ht,hm⟩
    exact ⟨G,mem_filter.mpr ⟨hg,ht⟩,hm⟩
  have hh (G) (hG : G ∈ S) : prob a₀ z (Y G) ≤ (ρ^27)^(2^n) :=
    h.ticket hl (mem_filter.mp hG).2
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul,mul_pow]
  have hd := h.wide
  have hk : S.card ≤ tax d^(2^n) := (card_filter_le _ _).trans (book_bound (by omega) _ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by have := h.small.1; positivity)

theorem Tests.failure (h : Tests a₀ z p d t w ρ) (hl : 3*r < L) (hr : rangeAt d n ≤ r)
    (x : Site L) :
    prob a₀ z (fun i B => Fails B p d (t i) (w i) x r) ≤
      vol (24*r) * ((tax d:ℝ)*ρ^27)^(2^n) := by
  have hd := h.wide
  have he : ((2:ℕ)^n)^128 ≤ L := (range_power (by omega : 0 < d) n).trans (by omega)
  apply (prob_union h.field (ball x (24*r))
    (fun y i B => Signed B p d (t i) (w i) n y) (fun i B ha => ha.signed hd hl hr)).trans
  apply (sum_le_card_nsmul _ _ _ (fun y _ => h.signed he y)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_ball _ _) (by have := h.small.1; positivity)

def thinTax := ((2:ℝ)^128)^32
def penalty (d : ℕ) := 49^3*(20*(d:ℝ))^32

theorem thinTax_pos : 0 < thinTax := by unfold thinTax; positivity

theorem decay32 {u : ℝ} (hu : 0 ≤ u) (ha : u * thinTax ≤ 1)
    (hr : r < rangeAt d (n+1)) :
    u^(2^n) * (r:ℝ)^32 ≤ (20*(d:ℝ))^32 := by
  have ht : (r:ℝ) ≤ 20*(d:ℝ)*((2:ℝ)^128)^(n+1) := by
    exact_mod_cast (show r ≤ 20*d*((2:ℕ)^128)^(n+1) by
      rw [← pow_mul,mul_assoc]; exact hr.le)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 32) (pow_nonneg hu _)).trans
  rw [mul_pow,mul_left_comm]
  apply mul_le_of_le_one_right (by positivity)
  have hv : (((2:ℝ)^128)^(n+1))^32 ≤ thinTax^(2^n) := by
    rw [← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ (by norm_num))) Nat.lt_two_pow_self
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg hu _)).trans (by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg hu thinTax_pos.le) ha)

theorem vol_scale (hr : 0 < r) (a : ℕ) :
    vol (a*r) ≤ (2*(a:ℝ)+1)^3 * (r:ℝ)^3 := by
  rw [vol,← mul_pow,Nat.cast_mul]
  apply pow_le_pow_left₀ (by positivity)
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith

theorem Tests.bad (h : Tests a₀ z p d t w ρ) (hl : 3*r < L) (hr : 20*d ≤ r)
    (ha : (tax d:ℝ)*ρ^27*thinTax ≤ 1) (x : Site L) :
    prob a₀ z (fun i B => Fails B p d (t i) (w i) x r) * (r:ℝ)^29 ≤ penalty d := by
  have hd := h.wide
  obtain ⟨n,hn,ht⟩ := range_choice (by omega : 0 < d) hr
  have hu : 0 ≤ (tax d:ℝ)*ρ^27 := by have := h.small.1; positivity
  have hv : vol (24*r) ≤ 49^3*(r:ℝ)^3 := by
    norm_num; have ht' := vol_scale (by omega : 0 < r) 24
    norm_num at ht'; exact ht'
  apply (mul_le_mul_of_nonneg_right
    ((h.failure hl hn x).trans (mul_le_mul_of_nonneg_right hv (pow_nonneg hu _)))
    (pow_nonneg (Nat.cast_nonneg _) _)).trans
  unfold penalty
  convert mul_le_mul_of_nonneg_left (decay32 hu ha ht) (by norm_num : (0:ℝ) ≤ 49^3) using 1
  ring

end Dyson.Core.Bridge
