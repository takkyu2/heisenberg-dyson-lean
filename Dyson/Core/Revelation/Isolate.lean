module
public import Dyson.Core.Revelation.Reduce
public import Dyson.Core.Polar.Highest

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Dilute Diamagnetic

def excess (hL : 3 ≤ L) (i : ℕ) (p z : ℝ) (n : ℕ) :=
  if hp : p ∈ Set.Icc (0:ℝ) 1 then residue (Tilt.grid hL hp n) z (threshold L i) else 0

def premium (s : ℝ) (i : ℕ) := (128/(2*smallRate i)^2+1)*(1+16384*Real.exp s)

variable {i : ℕ} {δ ε : ℝ}

theorem L4_eventually (hs : Bracket s i) (hc : Cold i) (hd : 0 < δ) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ hL : 3 ≤ side n,
      sampleD hL (dt s i j) (fugacity (side n) c) (slices i j) ≤ premium s i * δ +
        8*excess hL i (dt s i j) (fugacity (side n) c) (slices i j) := by
  have ht : 2*smallRate i ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos (by norm_num) (smallRate_pos _),by linarith [hc.small]⟩
  filter_upwards [sparse_control hs hc hd,eventually_gt_atTop (0:ℝ)] with c hp h₀
  filter_upwards [hp] with n hn
  have hvol : 0 < (side n:ℝ)^3 := by have := NeZero.pos (side n); positivity
  have hh := div_pos h₀ hvol
  have hz : fugacity (side n) c ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)⟩
  have hL : 3 ≤ side n := by have := side_ge n; omega
  filter_upwards [hn,mesh_eventually (side n) s i,discrete_fourth hL hs (c/(side n:ℝ)^3)]
    with j hj hm hf
  intro hL
  let hm' := hm.interval hs
  rw [sampleD,excess,dite_eq_left hm',dite_eq_left hm']
  exact L4 _ hz hd ht hvol (by rw [volume,Nat.cast_pow]) rfl (hj hL hm')
    (law_fourth _ (schedule_total _ _ _) hh.le (hf hm'))

def ClosedLimit (s : ℝ) (i : ℕ) := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ c : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ hL : 3 ≤ side n,
    excess hL i (dt s i j) (fugacity (side n) c) (slices i j) ≤ ε

theorem longitudinal (hs : Bracket s i) (hc : Cold i) (h : ClosedLimit s i) :
    Polar.Longitudinal s := by
  have hp : 0 < premium s i := by have := smallRate_pos i; unfold premium; positivity
  rw [Polar.Longitudinal,Metric.tendsto_nhds]
  intro ε he
  apply eventually_curry_iff.mpr
  filter_upwards [L4_eventually hs hc (show 0 < ε/4/premium s i by positivity),
    h (ε/32) (by positivity),eventually_gt_atTop (0:ℝ)] with c h₁ h₂ hc'
  filter_upwards [h₁,h₂] with n h₃ h₄
  have hl : 3 ≤ side n := by have := side_ge n; omega
  have hm : Rz (side n) 1 s c ≤ ε/2 := by
    apply le_of_tendsto (charge_limit hl hs hc')
    filter_upwards [h₃,h₄] with j hx hy
    have hb := hx hl
    rw [mul_div_cancel₀ _ hp.ne'] at hb
    exact hb.trans (by linarith [hy hl])
  change dist (Rz (side n) 1 s c) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Rz_nonneg _ zero_le_one hs.pos.le c)]
  linarith

end Dyson.Core.Revelation
