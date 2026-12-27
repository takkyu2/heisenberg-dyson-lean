module
public import Dyson.Core.Sweeps.Cost

/-! The error in the return estimate is independent of the
cardinality of the test, except for the explicit constant mode. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps.Circuit
open Finset Network Exposure Pass Ports Dyson.Core.Geometry Pass.Track

variable {L n r k T K : ℕ} [NeZero L] {p z δ A : ℝ}
variable {a : Circuit L} {P : Finset (Site L)}

def modeTerm (L K : ℕ) [NeZero L] (z : ℝ) := 8*K/((1-z)*Fintype.card (Site L))

def defect (A : ℝ) (k : ℕ) (u v : ℝ) :=
  4*fee*A*((16*massCoeff+1)/(k:ℝ)^3) + (4*fee*A+1)*u + (320*fee*A+40)*v

theorem defect_mono (hA : 0 ≤ A) {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    defect A k u v ≤ defect A k u' v' := by
  have := fee_pos
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity)))
    (mul_le_mul_of_nonneg_left hv (by positivity))

theorem cost_base (L : ℕ) [NeZero L] (hT : 0 < T) (hK : 0 < K) (hA : 0 ≤ A)
    (hd : 0 ≤ δ) :
    2 * (costCeiling L K k r T p z A δ / K) ≤
      modeTerm L K z + defect A k (err L p (4*T)) (stray p (4*T) r + δ) := by
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hf := fee_pos
  have hl : 0 ≤ err L p (4*T) := by unfold err; positivity
  have hs : 0 ≤ stray p (4*T) r + δ := by unfold stray scale; positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h0 : 2 * constantPrice L K z = modeTerm L K z * K := by
    unfold constantPrice modeTerm; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have h1 : 2*lossPrice A K * err L p (4*T) ≤ (4*fee*A+1)*err L p (4*T)*K := by
    unfold lossPrice
    linarith [mul_le_mul_of_nonneg_left hk hl]
  have h2 : 2*errorPrice A T * (2*(K*((4*(T:ℝ)+1)*(stray p (4*T) r+δ)))) ≤
      (320*fee*A+40)*(stray p (4*T) r+δ)*K := by
    have he := mul_le_mul_of_nonneg_left (show 4*(T:ℝ)+1 ≤ 5*T by linarith)
      (show 0 ≤ (16*fee*A+2)*(stray p (4*T) r+δ) by positivity)
    unfold errorPrice
    field_simp
    linarith
  unfold costCeiling defect heatPrice
  linarith

theorem Built.estimate (ha : Built p (4*T) a) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (ht : Timing p T k r) (hw : Window L r n)
    (hP : P.Nonempty) (ho : Overlap P r A) (hA : 0 ≤ A)
    (hd : 0 ≤ δ) (h : Risk L (4*T) p z r n δ) :
    a.trial.fully z P ≤ (modeTerm L P.card z +
      defect A k (err L p (4*T)) (stray p (4*T) r + δ))^P.card := by
  have hc := ha.checked hp
  have he := track_bound (a := a.trial) (u := a.track) hz ht hw ho hA hc.valid
    (fun _ _ => start _ _) hc.state hc.full
  have hn := hc.price_nonneg hz hA P k r n
  refine he.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (ha.price_le hp ⟨hz.1,hz.2.le⟩ h hA P k) (Nat.cast_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans (cost_base L ht.time (card_pos.mpr hP) hA hd)

end Dyson.Core.Sweeps.Circuit
