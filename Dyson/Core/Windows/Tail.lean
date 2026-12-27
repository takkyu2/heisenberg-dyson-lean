module
public import Dyson.Core.Windows.Dual

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

theorem var_bound (B : ℕ) [NeZero B] (σ : Spin (Site L)) :
    variance B σ ≤ (L:ℝ)^3 := by
  have hh (x : Site L) : (blur B (centeredSpin σ) x)^2 ≤ 1 :=
    by nlinarith [abs_le.mp (blur_bound B (centered_bound σ) x)]
  exact (sum_le_sum (s := univ) fun x _ => hh x).trans_eq (by simp)

def chance (L B : ℕ) [NeZero L] [NeZero B] (s η : ℝ) :=
  Dyson.Core.prob (spinLaw (L := L) s 0) {σ | η*(L:ℝ)^3 < variance B σ}

def Smooth (s η : ℝ) (B : ℕ) [NeZero B] : Prop :=
  ∃ A > 0, ∃ a > 0, ∀ L : ℕ, ∀ _ : NeZero L, B ≤ L →
    chance L B s η ≤ A * Real.exp (-a*L)

theorem chance_bound (hs : 0 ≤ s) (hk : Frame R k) (hh : 24*R/(B:ℝ) ≤ η/2) :
    chance L B s η ≤ risk k s (η/2) := by
  simp only [chance,risk,Dyson.Core.prob,tsum_fintype]
  refine sum_le_sum fun σ _ => ?_
  simp only [Set.indicator,Set.mem_ofPred_eq]
  have hv := variation_bound B hk σ
  have hx := mul_le_mul_of_nonneg_left hh (volume_pos L).le
  split_ifs <;> linarith [spinLaw_pos hs 0 σ]

theorem smooth (hs : 0 ≤ s) (h : Spatial s) (hη : 0 < η) :
    ∀ᶠ n in atTop, Smooth s η (side n) := by
  obtain ⟨A,hA,a,ha,N,hN⟩ := h (η/2) (by positivity)
  have hr : 0 < rad N := by unfold rad; positivity
  let _ : NeZero (rad N) := ⟨hr.ne'⟩
  filter_upwards [side_limit.eventually (eventually_ge_atTop (rad N:ℝ)),
    side_limit.eventually (eventually_ge_atTop (24*(rad N:ℝ)/(η/2)))] with n hn hx
  have hl : rad N ≤ side n := by exact_mod_cast hn
  refine ⟨A,hA,a,ha,fun L _ hL => ?_⟩
  have hh := hl.trans hL
  have hu : 24*(rad N:ℝ)/(side n:ℝ) ≤ η/2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos (side n)) : (0:ℝ) < side n),mul_comm (η/2)]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < η/2)).mp hx
  exact (chance_bound hs (rect hr hh) hu).trans (hN N le_rfl _ _ hh _ (rect hr hh))

end Dyson.Core.Windows
