module
public import Dyson.Core.Bridge.Estimate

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
open Dilute Filter Topology
variable {m U R : ℕ}


def blockSize (m : ℕ) := 10*radiusAt m
def rateBase (m : ℕ) := (dyad m)⁻¹
def shortTime (m : ℕ) := rateBase m ^ 108 / 128

theorem rate_unit (m : ℕ) : rateBase m ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨inv_pos.mpr (dyad_pos _),inv_le_one_of_one_le₀ (dyad_ge _)⟩

theorem short_unit (m : ℕ) : shortTime m ∈ Set.Ioc (0:ℝ) 1 := by
  obtain ⟨hp,hq⟩ := rate_unit m
  exact ⟨by unfold shortTime; positivity, by unfold shortTime; linarith [pow_le_one₀ hp.le hq (n := 108)]⟩

theorem short_le (hs : Bracket s m) : 2*shortTime m ≤ s := by
  have h1 : 1 ≤ dyad m ^ 8 := one_le_pow₀ (dyad_ge m)
  linarith [hs.1,(short_unit m).2]

theorem rate_scale (m : ℕ) : smallRate m = rateBase m^6 := by simp [smallRate,rateBase,inv_pow]

theorem block_eq (m : ℕ) : (blockSize m:ℝ) = (10*2^100)*dyad m^8 := by
  rw [blockSize,Nat.cast_mul,radius_eq]; push_cast; ring

theorem block_min (m : ℕ) : 100 ≤ blockSize m := by
  unfold blockSize; have := radius_large m; omega

def Sufficient (m : ℕ) : Prop :=
  Cold m ∧ rateBase m ≤ 1/2 ∧ (tax (blockSize m):ℝ)*rateBase m^27*thinTax ≤ 1

attribute [local irreducible] choices thinTax

theorem sufficient : ∀ᶠ m in atTop, Sufficient m := by
  let c : ℝ := (10*2^100)^3 * (choices:ℝ)^4 * thinTax
  filter_upwards [cold_eventually,dyad_top.eventually (eventually_ge_atTop 2),
    dyad_top.eventually (eventually_ge_atTop c)] with m hc he hh
  have hx := dyad_pos m
  refine ⟨hc,?_,?_⟩
  · rw [rateBase,inv_le_comm₀ hx (by norm_num)]; norm_num; exact he
  have hi : c ≤ dyad m ^ 3 := hh.trans (le_self_pow₀ (dyad_ge _) (by decide))
  have hv := (div_le_one (by positivity : (0:ℝ) < dyad m^3)).mpr hi
  convert hv using 1
  rw [tax,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,block_eq,rateBase,inv_pow]
  unfold c
  generalize (choices:ℝ) = x
  field_simp

theorem Sufficient.signals (ha : Sufficient m) (hs : Bracket s m)
    (hu : 0 < U) (hk : dt s m U*k ≤ 2*shortTime m) :
    24*dt s m U*k + ((2:ℝ)^blockSize m)⁻¹*Real.exp (120*dt s m U*slices m U) ≤ rateBase m^108 := by
  have hn := (hs.time hu).pos
  have hr := hs.stray_le hu
  let v := Real.exp (120*dt s m U*slices m U)
  have hv : 1 ≤ v := Real.one_le_exp_iff.mpr (by positivity)
  have hh : ((2:ℝ)^blockSize m)⁻¹*v ≤ rateBase m ^ 120 := by
    apply le_trans _ (show fineRate m ^ 10 ≤ rateBase m ^ 120 from by
      rw [fineRate,rateBase,one_div,inv_pow,← pow_mul,inv_pow])
    apply le_trans _ (pow_le_pow_left₀ (by unfold Sweeps.Circuit.stray Sweeps.Circuit.scale; positivity) hr 10)
    rw [blockSize,mul_comm 10, pow_mul, inv_mul_eq_div, Sweeps.Circuit.stray,div_pow]
    exact div_le_div_of_nonneg_right (le_self_pow₀ hv (by decide)) (by positivity)
  have hp := (rate_unit m).1.le
  have hf : rateBase m^120 ≤ rateBase m^108/2 := by
    rw [show 120 = 108 + 12 by decide,pow_add]
    have ht := (pow_le_pow_of_le_one hp (rate_unit m).2 (by decide : 1 ≤ 12)).trans
      ((pow_one _).le.trans ha.2.1)
    linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg hp 108)]
  rw [shortTime] at hk
  unfold v at hh
  linarith [pow_nonneg hp 108]

end Dyson.Core.Bridge
