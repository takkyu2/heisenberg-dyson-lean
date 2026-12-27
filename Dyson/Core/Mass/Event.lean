module
public import Dyson.Core.Mass.Lower

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}
variable {y w v x A B ρ : ℝ}

def massLower (L : ℕ) [NeZero L] (s ε : ℝ) (r : ℕ) :=
  Dyson.Core.prob (law (bond (L := L)) s) {ω | longMass r (run bond ω) < 2*m s - ε}

theorem length_plain (A : Lift α) (r : ℕ) : longMass r A = longMass r (plain A.perm) := rfl

theorem event (hs : 0 ≤ s) (hl : 0 ≤ l) (L : ℕ) [NeZero L] (r : ℕ) (ε : ℝ) :
    massLower L s ε r * Real.exp (-l*(2*m s-ε)) ≤ tilted L s r l := by
  let E := {ω : History (Edge L) | longMass r (run bond ω) < 2*m s - ε}
  have he := base_sum (L := L) hs (tilt r l)
  have hn (ω) : 0 ≤ E.indicator (law bond s) ω * Real.exp (-l*(2*m s-ε)) :=
    mul_nonneg (Set.indicator_nonneg (fun x _ => law_nonneg bond hs _) _)
      (Real.exp_pos _).le
  have hh (ω) : E.indicator (law bond s) ω * Real.exp (-l*(2*m s-ε)) ≤
      law bond s ω * tilt r l (run bond ω).perm := by
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt h) (neg_nonpos.mpr hl))) (law_nonneg _ hs _)
    rw [Set.indicator_of_notMem h,zero_mul]
    exact mul_nonneg (law_nonneg _ hs _) (tilt_pos _ _ _).le
  rw [massLower,Dyson.Core.prob,← tsum_mul_right]
  exact ((Summable.of_nonneg_of_le hn hh he.summable).tsum_le_tsum hh he.summable).trans_eq
    he.tsum_eq

theorem lower_one (hs : 0 ≤ s) (L : ℕ) [NeZero L] (r : ℕ) (ε : ℝ) :
    massLower L s ε r ≤ 1 := by
  have he := event hs (le_refl (0:ℝ)) L r ε
  simpa only [tilted,tilt,neg_zero,zero_mul,Real.exp_zero,mul_one,base_total L hs] using he

def extent (L r : ℕ) := min (L:ℝ) ((L:ℝ)^3 / r)
theorem extent_nn (L r : ℕ) : 0 ≤ extent L r := by unfold extent; positivity

theorem cover (hs : 0 ≤ s) (hk : 0 < κ) (hu : 0 < u) (hw : 0 < w) (hr : 0 < r)
    (he : 2*m s - ε + u ≤ y) (hl : l = κ*extent L r)
    (hh : (r:ℝ)/(u^2*(L:ℝ)^3) ≤ w → w * tilted L s r l ≤ 2 * Real.exp (-l*y)) :
    massLower L s ε r ≤ (2/w + Real.exp (κ*u/(w*u^2))) * Real.exp (-(κ*u)*extent L r) := by
  have hv := volume_pos L
  have hp := mul_nonneg hk.le (extent_nn L r)
  have hl' : 0 ≤ l := by rwa [← hl] at hp
  by_cases hc : (r:ℝ)/(u^2*(L:ℝ)^3) ≤ w
  · have ht := (mul_le_mul_of_nonneg_left (event hs hl' L r ε) hw.le).trans (hh hc)
    rw [← mul_assoc] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
    have h1 := (le_div_iff₀ (Real.exp_pos _)).mpr ht
    rw [mul_div_assoc,← Real.exp_sub] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀' hw]
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [show -(κ*u)*extent L r = -l*u by rw [hl]; ring]
    nlinarith [mul_le_mul_of_nonneg_left he hl']
  · refine (lower_one hs L r ε).trans ?_
    rw [add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [← Real.exp_add]
    apply Real.one_le_exp
    have he' : extent L r ≤ 1/(w*u^2) := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(lt_div_iff₀ (by positivity : 0 < u^2*(L:ℝ)^3)).mp (lt_of_not_ge hc)]
    have hl'' := mul_le_mul_of_nonneg_left he' (show 0 ≤ κ*u by positivity)
    rw [← mul_div_assoc,mul_one] at hl''
    linarith

variable {j : ℕ}

theorem along (hs : 0 < s) (hu : 0 < u) (hw : 0 < w)
    (ht : 0 < 1/2+m s-2*u) (hk : (1/2+m s-2*u)^k ≤ w)
    (hy : (1/2+m s-u)^k = y) (hy' : y = 64*((k:ℝ)+1)*w)
    (hR : 0 < R) (hL : R ≤ L) (hz : 1 ≤ z) (hj : 0 < j)
    (ha : 0 < a) (he : s = ((j:ℝ)+1)*a) (hc : 2*cost a (6*capacityN R) z ≤ y/4)
    (hη : 0 < η) (hη' : k*η ≤ w)
    (hδ : 0 < δ) (hd : δ * capacityN R ≤ markRate R a/2)
    (htail : Layers.radiusTail L s u ≤ Real.exp (-(δ*(L:ℝ)^3*y)))
    (hx : Real.log 2 ≤ δ*(L:ℝ)^3*y/4) (hκ : 0 < κ) (hκ' : κ*L ≤ δ*(L:ℝ)^3*y/4)
    (hb : κ*capacityN R ≤ Real.log 2)
    (hrisk : risk (label hR hL) s η ≤ Real.exp (-κ*L))
    (hε : 6*u ≤ ε) (hr : 0 < r) :
    massLower L s ε r ≤ (2/w + Real.exp (κ*u/(w*u^2))) * Real.exp (-(κ*u)*extent L r) := by
  let l := κ * extent L r
  have hl : 0 ≤ l := mul_nonneg hκ.le (extent_nn _ _)
  have hl' : l ≤ κ*L := mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le
  have hm : l*(capacityN R*r:ℝ) ≤ Real.log 2*(L:ℝ)^3 := by
    have he' : l*r ≤ κ*(L:ℝ)^3 := by
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right (L:ℝ) ((L:ℝ)^3/r)) hκ.le)
          (Nat.cast_nonneg r)).trans
      rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) (capacityN R)),
      mul_le_mul_of_nonneg_right hb (volume_pos L).le]
  have hf := finite hR hL hz hj ha he (by linarith : 0 ≤ 1/2+m s-u) hy hc hδ hd
    htail hx hl (hl'.trans hκ') hm
  rw [hy'] at hf
  refine cover (y := 2*(1/2+m s-2*u)-1-u) hs.le hκ hu hw hr (by linarith) (rfl : l = _) ?_
  intro hr'
  refine squeeze hw ((Real.exp_pos _).le.trans (tilted_lower L hs.le hl r))
    (volume_pos L) hf (upper (rect hR hL) hs.le hu ht.le hl hη.le r k) hk hr' hη'
    (hrisk.trans (Real.exp_le_exp.mpr ?_))
  nlinarith [mul_le_of_le_one_right hl (by linarith [(m_range hs.le).2] :
    2*(1/2+m s-2*u)-1-u ≤ 1)]

end Dyson.Core.Mass
