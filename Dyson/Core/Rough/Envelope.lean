module
public import Dyson.Core.Rough.Paid
public import Dyson.Core.Revelation.Isolate

@[expose] public section
noncomputable section
namespace Dyson.Core.Rough
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Flight Turns Offset
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n k r m j N : ℕ} [NeZero L] {p s z t v w δ : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
open Arch Shelter BoxFlux
variable {T W : Rows L hp n}

theorem young {V G : ℝ} (hv : 0 < V) :
    3*V^6*G ≤ V^22+(9/V^10)*G^2 := by
  field_simp
  linarith only [sq_nonneg (V^16-3*G),sq_nonneg (V^16),sq_nonneg G]

theorem error_nn (L j : ℕ) (hz : z < 1) (t : ℝ) : 0 ≤ errorPrice L j z t := by
  unfold errorPrice out
  have := residue_pos L t
  have := sub_pos.mpr hz
  positivity

theorem charge_nn (L d j : ℕ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ chargePrice L d j v w := by
  unfold chargePrice Offset.fee Flight.variance tailScale Arch.spread Geometry.vol
  positivity

theorem G_nn {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] {J : Trial α Ω} (a : Experiment J)
    (ha : a.Good) (hz : z ∈ Set.Ico (0:ℝ) 1) (i : Ω) (B : Finset α) : 0 ≤ a.value z i B := by
  apply le_trans _ ((ha B (J.view B i)).bound hz (a.forward_sub i B))
  rw [norm2_eq]
  exact mul_nonneg (sub_nonneg.mpr hz.2.le) (sq_nonneg _)

def offer (hL : 3 ≤ L) (T W : Rows L hp n) (m j N : ℕ) (z t v w : ℝ)
    (i : (many L hp n).Ω) (B : Finset (Site L)) :=
  let V := (L:ℝ)^3
  let g := (schedule hL hp n).value z i B
  errorPrice L j z t + chargePrice L (blockSize m) j v w * g +
    V^22 * (if spoil (hp:=hp) m N T W i B then 1 else 0) + (9/V^10)*g^2

theorem offered (hL : 3 ≤ L) (h : Order L m k n s z hp T W)
    (hr : Regime L (blockSize m) (rangeAt (blockSize m) N) j s (shortTime m) z t v w)
    (hv : 1 ≤ (1-z)*(L:ℝ)^3) (i : (many L hp n).Ω) (B : Finset (Site L))
    (hi : Closed ((schedule hL hp n).path i) B) (D : Finset (Site L)) :
    aperture (threshold L m) B * closedCost (Tilt.grid hL hp n) z i B D ≤
      2*(threshold L m)^2 * offer hL (hp:=hp) T W m j N z t v w i B := by
  let a := schedule hL hp n
  let G := a.value z i B
  let V := (L:ℝ)^3
  have hV : 0 < V := by unfold V;positivity
  have hz := h.setup.field
  have h₁ := error_nn L j hz.2 t
  have h₂ := charge_nn L (blockSize m) j hr.gap.le hr.size.le
  have h₃ : 0 ≤ G := G_nn _ (Experiment.good_schedule hL hp n) hz i B
  have he : 0 ≤ errorPrice L j z t+chargePrice L (blockSize m) j v w*G := by positivity
  have ht : 0 ≤ threshold L m := by unfold threshold; have := smallRate_pos m; positivity
  have hr₀ : 0 ≤ (9/V^10)*G^2 := by positivity
  have ho : 0 ≤ offer hL (hp:=hp) T W m j N z t v w i B := by
    unfold offer
    exact add_nonneg (add_nonneg he (mul_nonneg (by positivity) (by split <;> norm_num))) hr₀
  unfold aperture
  by_cases ha : 4*threshold L m ≤ B.card
  · rw [shut ha ht,zero_mul]; positivity
  have hc := screen _ ht B.card
  apply le_trans _ (mul_le_mul_of_nonneg_right hc.2 ho)
  apply mul_le_mul_of_nonneg_left _ hc.1
  have hb : thin L m B := by
    apply Nat.le_floor
    rw [volume,Nat.cast_pow]
    unfold threshold at ha
    linarith
  have hu : active (many L hp n).trial i B := by
    unfold active
    rw [a.record]
    exact ⟨disjoint_empty_right B,hi,fun x _ => Finset.notMem_empty _⟩
  unfold offer
  by_cases hf : spoil (hp:=hp) m N T W i B
  · simp only [hf,ite_true,mul_one]
    apply (universal hL hp hz hv i B D).trans
    exact (young (G:=G) hV).trans (add_le_add_left (le_add_of_nonneg_left he) _)
  simp only [hf,ite_false,mul_zero,add_zero]
  unfold BoxFlux.spoil at hf
  have hx := not_not.mp (not_and.mp (not_and.mp hf hb) hu)
  obtain ⟨ht,hc⟩ := hx
  have hd : blockSize m ≤ rangeAt (blockSize m) N := by
    unfold rangeAt;have := unit_size (blockSize m) N;omega
  have hx := typical_bound (h.scene hu ht) hd hc hr hL hp i (h.split i) D
  exact hx.trans (le_add_of_nonneg_right hr₀)

theorem loss (hL : 3 ≤ L) (h : Order L m k n s z hp T W)
    (hr : Regime L (blockSize m) (rangeAt (blockSize m) N) j s (shortTime m) z t v w)
    (hv : 1 ≤ (1-z)*(L:ℝ)^3) :
    excess hL m p z n ≤ assess (many L hp n).trial z ∅
      (offer hL (hp:=hp) T W m j N z t v w) / (L:ℝ)^3 := by
  let a := schedule hL hp n
  let f := offer hL (hp:=hp) T W m j N z t v w
  let K := 2*(threshold L m)^2
  have hK : 0 < K := by unfold K threshold;have := smallRate_pos m;positivity
  have he : Revelation.law a z (Revelation.cut (threshold L m) * closedCost (Tilt.grid hL hp n) z) ≤
      Revelation.law a z (fun i B _ => K * f i B) :=
    law_mono a (Set.Ico_subset_Icc_self h.setup.field)
      fun i B hi D _ => offered hL h hr hv i B hi D
  rw [law_forget,assess_scale] at he
  rw [Revelation.excess,dite_eq_left hp,Revelation.residue,volume,Nat.cast_pow]
  apply (div_le_div_of_nonneg_right he (by positivity)).trans
  exact (mul_div_mul_left _ _ hK.ne').le

def incident (L d N : ℕ) (s δ : ℝ) :=
  let V := (L:ℝ)^3
  V^22*risk L d N s δ + (9/V^10)*(fourthRate s*V^4)

theorem combined (hL : 3 ≤ L) (h : Order L m k n s z hp T W)
    (hr : Regime L (blockSize m) (rangeAt (blockSize m) N) j s (shortTime m) z t v w)
    (hv : 1 ≤ (1-z)*(L:ℝ)^3) (ht : 120*p ≤ 1)
    (hf : Bridge.prob (many L hp n).trial z (BoxFlux.spoil (hp:=hp) m N T W)
      ≤ risk L (blockSize m) N s δ) :
    excess hL m p z n ≤ errorPrice L j z t + incident L (blockSize m) N s δ +
      chargePrice L (blockSize m) j v w * sampleGain hL p z n := by
  let V := (L:ℝ)^3
  have hV : 1 ≤ V := one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
  have hz := h.setup.field
  have ha := mean_fourth hL hp h.setup.total ht hz hv
  have hh := Rough.loss hL h hr hv
  unfold offer at hh
  simp only [assess_add,assess_scale,assess_const _ _ (Set.Ico_subset_Icc_self hz)] at hh
  unfold Bridge.prob at hf
  have he := mul_le_mul_of_nonneg_left hf (show 0 ≤ V^22 by positivity)
  have hj := mul_le_mul_of_nonneg_left ha (show 0 ≤ 9/V^10 by positivity)
  have hi : 0 ≤ incident L (blockSize m) N s δ := by
    have hn : 0 ≤ risk L (blockSize m) N s δ :=
      (assess_nonneg _ _ (Set.Ico_subset_Icc_self hz) (fun _ _ => by split <;> norm_num)).trans hf
    unfold incident fourthRate
    positivity
  apply hh.trans
  rw [sampleGain,dite_eq_left hp,div_le_iff₀ (show 0 < (L:ℝ)^3 by positivity),add_mul,
    mul_assoc _ (_ / _),div_mul_cancel₀ _ (by positivity)]
  have hb := le_mul_of_one_le_right (add_nonneg (error_nn L j hz.2 t) hi) hV
  simp only [incident] at hb ⊢
  unfold V at *
  linarith only [hb,he,hj]

end Dyson.Core.Rough
