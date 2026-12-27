module
public import Dyson.Core.Bridge.Transfer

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
variable {P : Finset (Finset (Site L))} {g E : Site L → ℝ}


/-- Dimensionless auxiliary field for a spatial test. -/
structure Scale (L R : ℕ) (b : ℝ) : Prop where
  wide : 4 ≤ R
  fits : R ≤ L
  positive : 0 < b
  small : b ≤ 1
  floor : 1 ≤ b^4 * R

def bias (b : ℝ) (R : ℕ) := 1 - (b / (R:ℝ))^2

omit [NeZero L] in
theorem Scale.pos (h : Scale L R b) : 0 < R := lt_of_lt_of_le (by decide) h.wide

omit [NeZero L] in
theorem Scale.rate (h : Scale L R b) : b / (R:ℝ) ∈ Set.Ioc (0:ℝ) (1/4) := by
  have hr := h.pos
  have hb := h.positive
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [h.small,show (4:ℝ) ≤ R by exact_mod_cast h.wide]

omit [NeZero L] in
theorem Scale.bright (h : Scale L R b) : Bright L (bias b R) := by
  have hr := h.pos
  obtain ⟨hp,hq⟩ := h.rate
  refine ⟨⟨by unfold bias; nlinarith,by unfold bias; nlinarith⟩,?_⟩
  rw [bias,sub_sub_cancel]
  apply h.floor.trans
  calc
    _ = ((b/R)^2)^2 * (R:ℝ)^5 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.fits) _) (by positivity)

omit [NeZero L] in
theorem little_radius (h : Scale L R b) (hd : 100 ≤ d) (hw : (20*d)^16 ≤ R) :
    ∃ r, 20*d ≤ r ∧ 3*r < L ∧ 1 ≤ b/(R:ℝ)*r^29 ∧ r^11 ≤ R := by
  have hr := h.pos
  have hex : ∃ r : ℕ, R ≤ r^16 := ⟨R,Nat.le_self_pow (by decide) _⟩
  let r := Nat.find hex
  have hu : R ≤ r^16 := Nat.find_spec hex
  have hl : 20*d ≤ r := le_of_not_gt fun hn =>
    (Nat.pow_lt_pow_left hn (by decide : 16 ≠ 0)).not_ge (hw.trans hu)
  have hm : (r-1)^16 < R := lt_of_not_ge (Nat.find_min hex (by change r-1 < r; omega))
  have h1 : r^11 ≤ R := by
    apply le_of_mul_le_mul_left _ (show (0:ℕ) < 2^16 by decide)
    calc
      _ ≤ r^5 * r^11 := Nat.mul_le_mul_right _ ((show (2:ℕ)^16 ≤ 10^5 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
      _ = r^16 := (pow_add r 5 11).symm
      _ ≤ (2*(r-1))^16 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hm.le
  refine ⟨r,hl,?_,?_,h1⟩
  · apply lt_of_lt_of_le _ (h1.trans h.fits)
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 11))
    rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hb := h.positive
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hu' : (R:ℝ) ≤ (r:ℝ)^16 := by exact_mod_cast hu
  have hf : 1 ≤ b*r^4 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [one_pow,mul_pow,← pow_mul]
    exact h.floor.trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  calc
    (R:ℝ) ≤ (r:ℝ)^16 := hu'
    _ ≤ b*r^4 * (r:ℝ)^16 := le_mul_of_one_le_left (by positivity) hf
    _ ≤ _ := by
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (by decide)) hb.le

def spatialCost (s : ℝ) (m : ℕ) :=
  |Closs s (shortTime m) (blockSize m)| + 70000 * |Cgrad s (shortTime m) (blockSize m)|

omit [NeZero L] in
theorem Xerror_bound (h : Scale L R b) (hr : r^11 ≤ R) :
    Xerror s (shortTime m) (blockSize m) r R (b/R) ≤ spatialCost s m * b := by
  have hp := h.positive
  have hn := h.pos
  have hr' : (r:ℝ)^11 ≤ R := by exact_mod_cast hr
  rw [Xerror,spatialCost,add_mul]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity : 0 ≤ b/(R:ℝ))) (by positivity : 0 ≤ (r:ℝ)^11)).trans
    apply (mul_le_mul_of_nonneg_left hr' (by positivity)).trans_eq
    field_simp
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_abs_self _) (by positivity : 0 ≤ b/(R:ℝ))) (by positivity : 0 ≤ 70000*(R:ℝ))).trans_eq
  field_simp

theorem Sufficient.spatial (ha : Sufficient m) (hs : Bracket s m)
    (hl : Spacious L m) (h : Scale L R b) (hw : (20*blockSize m)^16 ≤ R)
    (hP : Cells R P) (hf : ∀ x, |f x| ≤ 1) :
    2*(1-bias b R)*Xmean (heat L s) (bias b R) f ≤ spatialCost s m * b * (L:ℝ)^3 +
      average (heat L s) (bias b R) (fun a => imbalance P f (covered a)) := by
  obtain ⟨r,hr,hl',hg,hc⟩ := little_radius h (block_min m) hw
  exact (ha.transfer hs hl h.bright h.rate.1 (by rw [bias,sub_sub_cancel]) hP h.pos
    hr hl' hg hf).trans (add_le_add (mul_le_mul_of_nonneg_right (Xerror_bound h hc)
      (by positivity)) le_rfl)

end Dyson.Core.Bridge
