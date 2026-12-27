module
public import Dyson.Core.Shelter.Regime

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

open Arch Turns Flight
variable {v w₀ : ℝ} {U : Curve (Site L)} {P : Aug (Site L)} {X : Site L → ZMod L}
variable (h : Scene B l u d k n s b p z) (hr : d ≤ r)
variable (hc : Typical B l u d r p) (hs : Regime L d r m s b z t v w₀)
include h hr hc hs

theorem controls (hm : Mix X B B U P)
    (he : ∀ G t F, send G t p F B (l++u) = alter G t (U t) *ᵥ F) :
    ∃ G, ∀ y, |y| = t →
      Control (Relax.area B p d l u r) (changeK B z G U y) (1-z)
        (lossPrice L d r s b t) := by
  have hp : 0 < r := by have := h.wide;omega
  obtain ⟨G,hG⟩ := gauge hp hs.width hc.high
  refine ⟨G,fun y hy => ?_⟩
  have hq := qRate_ge d r (h.early.1.trans_le (h.low.trans h.high)).le h.early.1.le
  have ht (e) : |y*delta G e| ≤ 1/2 := by
    rw [abs_mul,hy]
    exact (mul_le_mul_of_nonneg_left (hG.bound hp e) hs.time.le).trans
      ((le_mul_of_one_le_left (by have := hs.time;positivity) hq).trans
        (hs.rise.trans (by norm_num)))
  have hg : Plan B l u d k n r s b p z y G := ⟨h,hc.fast,ht,hr,hc.tower,hG⟩
  rw [← hy]
  exact hg.control hc.flows (by rw [hy];exact hs.rise) hm (he G y)
    (by rw [hy];exact hs.low)

theorem typical_bound (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (i : (many L hp n).Ω) (hi : tape L hp n i = l++u) (D : Finset (Site L)) :
    closedCost (Tilt.grid hL hp n) z i B D ≤ errorPrice L m z t+
      chargePrice L d m v w₀ * (schedule hL hp n).value z i B := by
  let a := schedule hL hp n
  let T := Tilt.grid hL hp n
  let j := (many L hp n).trial.view B i
  have ht := (tape_ok L hp n).1
  have h₁ := grid_valid hL hp n B j
  have h₂ : (many L hp n).trial.next B j = B := by
    unfold j
    rw [Trial.next_seen,← ht.last,hi,h.close]
  rw [h₂] at h₁
  have he (G t F) : send G t p F B (l++u) = alter G t (T.fresh B j t) *ᵥ F := by
    rw [← hi]
    exact replay_grid hL hp n B i G t F
  obtain ⟨G,hg⟩ := controls h hr hc hs h₁ he
  have hk : kernel (a.layerAt i B) = blind B * carry p B (l++u) := by
    rw [Experiment.layerAt,a.transition,← hi,← ht.reveal];rfl
  have hb : Submarkov (kernel (a.layerAt i B))ᵀ := by
    rw [hk]
    refine ⟨fun i j => (cut_sub h.flow.forward B).nonneg _ _,fun i => ?_⟩
    apply le_trans _ (h.flow.backward.total i)
    refine sum_le_sum fun j _ => ?_
    rw [transpose_apply,blind_left,transpose_apply]
    split
    · exact h.flow.forward.nonneg _ _
    exact le_rfl
  have hd := decay h hr hc hs
  have hv := hs.time
  have hf : Decay (Turns.R (Relax.area B p d l u r) (z • kernel (a.layerAt i B))) m
      (64000*w₀^5) (tailScale L d v) v := by rw [hk]; exact hd
  have hh := charge_estimate (T:=T) (i:=i) h₁ h.field
    (Experiment.good_schedule hL hp n) hb hv (hg _ (abs_of_pos hv))
    (hg _ (by rw [abs_neg,abs_of_pos hv])) hs.long hf hf.ha hf.hb hf.hv D
  simpa only [T,errorPrice,chargePrice,volume] using! hh

end Dyson.Core.Shelter
