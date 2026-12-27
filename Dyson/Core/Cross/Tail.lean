module
public import Dyson.Core.Cross.Loss

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}

def Uniform (s : ℝ) := ∃ C > 0, ∃ N ≥ 4, Concentrates s C N

theorem delta_tail (hs : 0 ≤ s) (hc : Uniform s) (u : Point) (hη : 0 < η) :
    ∃ a > 0, ∃ K : ℕ, ∀ {L : ℕ} [NeZero L], K ≤ L → ∀ g : Site L → ℝ,
    (∀ x, |g x| ≤ 1) → tail s (delta u g) (η*(L:ℝ)^3) ≤ 2*Real.exp (-a*(L:ℝ)^3) := by
  obtain ⟨C,hC,N,hN,hc⟩ := hc
  obtain ⟨c,hc,K,hK,h⟩ := hc.fixed hC (show 0 < η/4 by positivity)
  let D := ∑ i, (u i).natAbs
  have hd : near 0 u D := by
    intro i
    have hh : (u i).natAbs ≤ D := single_le_sum (f := fun j => (u j).natAbs)
      (fun j _ => by positivity) (mem_univ i)
    simp only [Pi.zero_apply]; omega
  obtain ⟨R,hr⟩ := exists_nat_gt ((9+3*D)/η + K : ℝ)
  have hk : K ≤ R := by
    have : (K:ℝ) < R := by linarith [show 0 < (9+3*D)/η by positivity]
    exact_mod_cast this.le
  have hn : 0 < R := by omega
  let _ : NeZero R := ⟨hn.ne'⟩
  have hx : (9+3*D)/(R:ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm η]
    exact (div_le_iff₀ hη).mp (by linarith [Nat.cast_nonneg (α := ℝ) K])
  refine ⟨c/R^2,by positivity,R^2,?_⟩
  intro L _ hL g hg
  have hl : R ≤ L := (Nat.le_self_pow (by decide : (2:ℕ)≠0) R).trans hL
  let k := label hn hl
  let f := delta u g
  have hu := h hk hl (rect hn hl).cells (centre_bound k (delta_bound u hg))
    ((rect hn hl).centered _)
  rw [show -(c/(R:ℝ)^2)*(L:ℝ)^3 = -(c*(L:ℝ)^3/R^2) by ring]
  apply le_trans _ hu
  simp only [tail,Dyson.Core.prob,tsum_fintype]
  refine sum_le_sum fun σ _ => ?_
  have hi : η*(L:ℝ)^3 < |Df f σ| → η/4*(L:ℝ)^3 < |Df (centre k f) σ| := by
    intro ht
    obtain ⟨w,hw,he⟩ := centering k f σ
    have hd := (boundary_delta hl hL hd hg w hw).trans
      (mul_le_mul_of_nonneg_left hx (volume_pos L).le)
    rw [he] at ht
    have hh := ht.trans_le (abs_add_le _ _)
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    unfold k f at *
    linarith
  simp only [Set.indicator,Set.mem_ofPred_eq]
  split_ifs <;> first | exact le_rfl | exact (spinLaw_pos hs _ _).le | exact False.elim (by tauto)

end Dyson.Core.Cross
