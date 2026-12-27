module
public import Dyson.Core.Boxes.Stages
public import Dyson.Core.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ} {u : α → ℝ}
variable {k : Site L → ι} {j : Site L → κ} {g : Site L → ℝ}

theorem risk_mono (hs : 0 ≤ s) (k : Site L → ι) {x y : ℝ} (h : x ≤ y) :
    risk k s y ≤ risk k s x := by
  simp only [risk,Dyson.Core.prob,tsum_fintype]
  refine sum_le_sum fun σ _ => ?_
  simp only [Set.indicator,Set.mem_ofPred_eq]
  have he := mul_le_mul_of_nonneg_right h (volume_pos L).le
  have hu := spinLaw_pos hs 0 σ
  split_ifs <;> linarith

def Spatial (s : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A > 0, ∃ a > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∀ L : ℕ, ∀ _ : NeZero L, rad n ≤ L →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (k : Site L → ι),
      Frame (rad n) k → risk k s η ≤ A * Real.exp (-a*L)

theorem multiscale (hs : 0 ≤ s) (hC : 0 < C) (h : Concentrates s C N) : Spatial s := by
  intro η hη
  obtain ⟨c,K,hk⟩ := make hs hC (show 0 < η/2 by positivity) h
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((allowance_lim (η/2) C).eventually
    (gt_mem_nhds (show η/2 < η by linarith)))
  let a := fast c / 2
  have hc := hk.rate
  have ha : 0 < a := by unfold a fast; positivity
  refine ⟨2*(1+1/a),by positivity,a,ha,K+D,?_⟩
  intro n hn L _ hL ι _ _ k hf
  apply (risk_mono hs k (hD n (by omega)).le).trans
  apply (hk.go (by omega) hf hL).trans
  have he : ((↑(L-n):ℝ)+1) ≤ (1+1/a)*Real.exp (a*L) :=
    (add_le_add (Nat.cast_le.mpr (Nat.sub_le L n)) le_rfl).trans
      (Angular.absorb_volume ha (by positivity))
  apply (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ 2*Real.exp (-(fast c*L)))).trans_eq
  rw [show fast c = 2*a by unfold a; ring]
  calc
    _ = 2*(1+1/a)*(Real.exp (a*L)*Real.exp (-(2*a*L))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem spatial_eventually : ∀ᶠ s : ℝ in atTop, Spatial s := by
  filter_upwards [eventually_ge_atTop (0:ℝ),MeasureSpin.F] with s hs h
  obtain ⟨C,hC,N,_,h⟩ := h
  exact multiscale hs hC h

end Dyson.Core.Boxes
