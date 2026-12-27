module
public import Dyson.Core.Bridge.Fund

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
variable {τ A : ℝ}
variable {i : Ω} {δ : ℝ}


abbrev Meter (L : ℕ) (Ω : Type) := Ω → Finset (Site L) → Site L → ℝ

def amount (a : Trial (Site L) Ω) (z : ℝ) (F : Meter L Ω) :=
  assess a z ∅ (fun i B => ∑ x, F i B x)

def active (a : Trial (Site L) Ω) (i : Ω) (B : Finset (Site L)) :=
  Candidate (a.wire i) ∅ B

variable {F H : Meter L Ω}

theorem amount_sum (a : Trial (Site L) Ω) (z : ℝ) (F : Meter L Ω) :
    amount a z F = ∑ x, assess a z ∅ (fun i B => F i B x) := by rw [amount,assess_sum]

theorem amount_add (a : Trial (Site L) Ω) (z : ℝ) (F H : Meter L Ω) :
    amount a z (fun i B x => F i B x + H i B x) = amount a z F + amount a z H := by
  simp only [amount,sum_add_distrib,assess_add]

theorem amount_scale (a : Trial (Site L) Ω) (z : ℝ) (c : ℝ) (F : Meter L Ω) :
    amount a z (fun i B x => c * F i B x) = c * amount a z F := by
  simp only [amount,← Finset.mul_sum,assess_scale]

theorem amount_div (a : Trial (Site L) Ω) (z : ℝ) (c : ℝ) (F : Meter L Ω) :
    amount a z (fun i B x => F i B x / c) = amount a z F / c := by
  simpa only [div_eq_inv_mul] using amount_scale a z c⁻¹ F

theorem amount_swap {ι : Type} (a : Trial (Site L) Ω) (z : ℝ) (S : Finset ι) (f : ι → Meter L Ω) :
    amount a z (fun i B x => ∑ j ∈ S, f j i B x) = ∑ j ∈ S, amount a z (f j) := by
  simp only [amount_sum,assess_sum]
  exact sum_comm

theorem amount_le (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i B, active a₀ i B → ∀ x, F i B x ≤ H i B x) :
    amount a₀ z F ≤ amount a₀ z H :=
  assess_mono _ _ hz fun i B hi => sum_le_sum fun x _ => h i B hi x

theorem amount_local (a : Trial (Site L) Ω) (z : ℝ) (F : Meter L Ω) (h : ∀ x,
    assess a z ∅ (fun i B => F i B x) ≤ A) : amount a z F ≤ A*(L:ℝ)^3 := by
  rw [amount_sum]
  simpa only [nsmul_eq_mul,card_univ,volume,Nat.cast_pow,mul_comm] using
    sum_le_card_nsmul univ _ _ (fun x _ => h x)

theorem amount_ball (hz : z ∈ Set.Icc (0:ℝ) 1) (r : ℕ)
    (h : ∀ i B, active a₀ i B → ∀ x, 0 ≤ F i B x) :
    amount a₀ z (fun i B => around r (F i B)) ≤ vol r * amount a₀ z F := by
  rw [amount,amount,← assess_scale]
  exact assess_mono _ _ hz fun i B hi => sum_around (h i B hi) _

theorem amount_fund (a : Trial (Site L) Ω) (z : ℝ) (d j : ℕ) (τ : ℝ)
    (F H : Meter L Ω) :
    amount a z (fun i B x => fund d j τ (F i B x) (around (24*j) (H i B) x)) =
    fixedPrice d * (τ*j^11 * amount a z F +
      amount a z (fun i B => around (24*j) (H i B)) / (τ*j^5)) := by
  simp only [fund,amount_scale,amount_add,amount_div]

def upfront (d : ℕ) := (20*(d:ℝ))^13+2^13*penalty d

theorem Tests.bill (h : Tests a₀ z p d t w ρ) (hl : 3*j < L) (hj : 20*d ≤ j)
    (ha : (tax d:ℝ)*ρ^27*thinTax ≤ 1) (x : Site L) :
    prob a₀ z (fun i B => raiseAt B p d (t i) (w i) x j) * (j:ℝ)^13 ≤ upfront d := by
  have hd := h.wide
  have hp : 0 ≤ penalty d := by unfold penalty; positivity
  unfold upfront
  by_cases he : j = 20*d
  · subst j
    exact (mul_le_of_le_one_left (by positivity) (prob_one h.field _)).trans
      (le_add_of_le_of_nonneg (by push_cast; rfl) (by positivity))
  have hr : 20*d ≤ j-1 := by omega
  have heq : (j:ℝ) ≤ 2*((j-1:ℕ):ℝ) := by exact_mod_cast (show j ≤ 2*(j-1) by omega)
  have hh := h.bad (by omega) hr ha x
  have hm : (j:ℝ)^13 ≤ 2^13*((j-1:ℕ):ℝ)^29 := by
    apply (pow_le_pow_left₀ (by positivity) heq 13).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by
      exact_mod_cast (show 1 ≤ j-1 by omega)) (by decide : 13 ≤ 29)) (by norm_num)
  simp only [raiseAt,he,false_or]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  apply (mul_le_mul_of_nonneg_left hm (assess_nonneg a₀ ∅ h.field
    (fun _ _ => by dsimp only; split <;> simp))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Dyson.Core.Bridge
