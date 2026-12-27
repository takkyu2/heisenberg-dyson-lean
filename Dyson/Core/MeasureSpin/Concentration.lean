module
public import Dyson.Core.MeasureSpin.Generating

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}
open Exposure Bridge
variable {R m : ℕ} {b : ℝ} {U : Finset (Finset (Site L))}
open Filter
variable {C η ε : ℝ} {N : ℕ}

def tail (s : ℝ) (f : Site L → ℝ) (t : ℝ) :=
  Dyson.Core.prob (spinLaw s 0) {σ | t < |Df f σ|}

def constant (s : ℝ) (m : ℕ) := 512*(2+factorCost s m)

theorem constant_pos (s : ℝ) (m : ℕ) : 0 < constant s m := by
  have := factor_nonneg s m; unfold constant; positivity

omit [NeZero L] in
theorem exponent (h : Scale L R b) (hb : b < 1) (s : ℝ) (m : ℕ) :
    rate R b * (constant s m*(L:ℝ)^3 / Real.log (1/b)) =
      (1+factorCost s m)*budget L R b + budget L R b := by
  have hl := Real.log_pos ((one_lt_div h.positive).mpr hb)
  rw [rate,budget,constant]; field_simp; ring

theorem finite_F (ha : Sufficient m) (hs : Bracket s m) (hl : Spacious L m)
    (h : Scale L R b) (hb : b < 1) (hw : (20*blockSize m)^16 ≤ R) (hu : Cells R U)
    (hf : ∀ x, |f x| ≤ 1) (hc : Centered U f) :
    tail s f (constant s m * (L:ℝ)^3 / Real.log (1/b)) ≤
      2*Real.exp (-(b^2 * (L:ℝ)^3 / R^2)) := by
  have hr : 0 ≤ rate R b := mul_nonneg
    (div_nonneg (Real.log_pos ((one_lt_div h.positive).mpr hb)).le (by norm_num))
    (div_nonneg (sub_nonneg.mpr h.bright.1.2.le) (by norm_num))
  rw [← show budget L R b = b^2 * (L:ℝ)^3 / R^2 from by
    rw [budget,scaleField,bias,sub_sub_cancel,div_pow,div_mul_eq_mul_div]]
  refine two_sided (fun σ => (spinLaw_pos hs.pos.le _ σ).le) hr (exponent h hb s m)
    (generating ha hs hl h hw hu hf hc) ?_
  have hf' : ∀ x, |(-f) x| ≤ 1 := by simpa using hf
  have hc' : Centered U (-f) := fun D hd => by simp [hc D hd]
  have he (σ) : Df (-f) σ = - Df f σ := by simp [Df,neg_div]
  simpa only [he] using generating ha hs hl h hw hu hf' hc'

def Concentrates (s C : ℝ) (N : ℕ) : Prop :=
  ∀ {L : ℕ} [NeZero L] {R : ℕ}, N ≤ R → R ≤ L →
  ∀ {U : Finset (Finset (Site L))}, Cells R U →
  ∀ {f : Site L → ℝ}, (∀ x, |f x| ≤ 1) → Centered U f →
  ∀ {b : ℝ}, 0 < b → b < 1 → 1 ≤ b^4 * R →
    tail s f (C * (L:ℝ)^3 / Real.log (1/b)) ≤ 2*Real.exp (-(b^2 * (L:ℝ)^3 / R^2))

theorem F : ∀ᶠ s : ℝ in atTop, ∃ C > 0, ∃ N ≥ 4, Concentrates s C N := by
  filter_upwards [bracket_eventually sufficient] with s hh
  obtain ⟨m,hs,hm⟩ := hh
  obtain ⟨n,hn⟩ := eventually_atTop.mp hm.large
  refine ⟨constant s m,constant_pos _ _,4+n+(20*blockSize m)^16,by omega,?_⟩
  intro L hL R hR hrl U hu f hf hc b hb hb' hbr
  exact finite_F hm hs (hn L (by omega) hL)
    ⟨by omega,hrl,hb,hb'.le,hbr⟩ hb' (by omega) hu hf hc

theorem Concentrates.fixed (h : Concentrates s C N) (hC : 0 < C) (hη : 0 < η) :
    ∃ c > 0, ∃ K ≥ N, ∀ {L : ℕ} [NeZero L] {R : ℕ}, K ≤ R → R ≤ L →
    ∀ {U : Finset (Finset (Site L))}, Cells R U →
    ∀ {f : Site L → ℝ}, (∀ x, |f x| ≤ 1) → Centered U f →
    tail s f (η*(L:ℝ)^3) ≤ 2*Real.exp (-(c * (L:ℝ)^3 / R^2)) := by
  let b := Real.exp (-(C/η))
  have hb : 0 < b := Real.exp_pos _
  have hu : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  refine ⟨b^2,by positivity,N + ⌈1/b^4⌉₊,by omega,?_⟩
  intro L _ R hR hL U hU f hf hc
  have hh : 1 ≤ b^4*R := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by omega)))
  have he : C*(L:ℝ)^3 / Real.log (1/b) = η*(L:ℝ)^3 := by
    rw [one_div,Real.log_inv,show Real.log b = -(C/η) from Real.log_exp _,neg_neg]
    field_simp
  rw [← he]
  exact h (by omega) hL hU hf hc hb hu hh

theorem Concentrates.FM_s (h : Concentrates s C N) (hn : 4 ≤ N) (he : 0 < ε)
    (he' : ε ≤ 1/2) (hr : N ≤ R) (hl : R ≤ L)
    (hu : Cells R U) (hf : ∀ x, |f x| ≤ 1) (hc : Centered U f) :
    tail s f (2*C * (L:ℝ)^3 / (ε*Real.log R)) ≤
      2*Real.exp (-((L:ℝ)^3 / (R:ℝ)^((2:ℝ)+ε))) := by
  have hR : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have h0 := zero_lt_one.trans hR
  have hp := Real.log_pos hR
  let b := Real.exp (-(ε*Real.log R/2))
  have hb : 0 < b := Real.exp_pos _
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hw : 1 ≤ b^4*R := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_one,
      Real.log_mul (by positivity) h0.ne',Real.log_pow,show Real.log b = _ from Real.log_exp _]
    push_cast; nlinarith
  have hu' : C*(L:ℝ)^3 / Real.log (1/b) = 2*C * (L:ℝ)^3 / (ε*Real.log R) := by
    rw [one_div,Real.log_inv,show Real.log b = _ from Real.log_exp _]; ring
  have hv : b^2 * (L:ℝ)^3 / R^2 = (L:ℝ)^3 / (R:ℝ)^((2:ℝ)+ε) := by
    have ht : b^2 * (R:ℝ)^ε = 1 := by
      unfold b
      rw [← Real.exp_nat_mul,Real.rpow_def_of_pos h0,← Real.exp_add]
      push_cast; rw [show 2 * -(ε*Real.log R/2) + Real.log R*ε = 0 by ring,Real.exp_zero]
    rw [Real.rpow_add h0,Real.rpow_two]
    field_simp
    linear_combination (L:ℝ)^3*ht
  rw [← hu',← hv]
  exact h hr hl hu hf hc hb hb' hw

end Dyson.Core.MeasureSpin
