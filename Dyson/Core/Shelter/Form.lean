module
public import Dyson.Core.Shelter.Young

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

theorem total_bill {q : ℝ} (hr : 0 < r) (hg : Gauge A r G) (E W : Site L → ℝ) :
    ∑ e, localBill d r G t q E W e ≤
      6 * (∑ x, localCost d r E x) + 768*q^2*t^2*(9*r)^2*norm2 W := by
  have h1 (e : Edge L) :
      localBill d r G t q E W e ≤ 2*localCost d r E e.1 + 256*q^2*t^2*(9*r)^2*W e.1^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hg.bound hr e) 2
    rw [sq_abs] at hh
    unfold localBill
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 256*q^2*t^2*W e.1^2 by positivity)]
  refine (sum_le_sum (s:=univ) fun e _ => h1 e).trans ?_
  rw [Fintype.sum_prod_type,norm2_eq,l2_sq]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum,sum_add_distrib]
  exact le_of_eq (by ring)

theorem aggregate_pos (d r : ℕ) (hs : 0 ≤ s) (hb : 0 ≤ b) : 0 ≤ aggregate d r s b := by
  have := vol_pos (24*r)
  unfold aggregate unitPrice timeRate
  positivity

def qRate (d r : ℕ) (s b : ℝ) := multiplier s r (aggregate d r s b)
def lossPrice (L d r : ℕ) (s b T : ℝ) :=
  leakage L r s (levelPrice (Nat.log 2 L) r) T (aggregate d r s b) * vol (4*r)

theorem loss_pos (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ lossPrice L d r s b t := by
  exact mul_nonneg (leakage_pos hs (by unfold levelPrice;positivity) ht
    (aggregate_pos d r hs hb)) (vol_pos _).le

theorem qRate_ge (d r : ℕ) (hs : 0 ≤ s) (hb : 0 ≤ b) : 1 ≤ qRate d r s b := by
  rw [qRate,multiplier]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (aggregate_pos d r hs hb))

theorem deposit_le (G : Site L → ℝ) (t : ℝ) (_hp : 0 ≤ p) (F : Site L → ℝ)
    (B : Finset (Site L)) (l : Strip L) :
    (∑ i, deposit G t p F B l i)/8 - 2*(norm2 F - F ⬝ᵥ send G t p F B l) ≤
      norm2 (send G t p F B l)-norm2 F+spent G t p F B l/4 := by
  have he := sum_nonneg (s:=univ)
    (fun i _ => sq_nonneg (F i - send G t p F B l i))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← Finset.mul_sum] at he
  rw [deposited,norm2_eq,norm2_eq,l2_sq,l2_sq,dotProduct]
  linarith only [he]

variable (h : Plan B l u d k n r s b p z t G)
include h in
theorem Plan.lower (hc : Calm (axisFlux B (l++u)) (Nat.log 2 L) r)
    (ht : qRate d r s b*(|t| * (9*r)) ≤ 1/256) (hf : Vanish B F) :
    F ⬝ᵥ (send G t p F B (l++u)) ≤ norm2 F +
      lossPrice L d r s b |t| * norm2 (Turns.gate (Relax.area B p d l u r) *ᵥ F) := by
  let E := resource s b r G t p F B (l++u)
  let W := smooth B p d l u r F
  let q := qRate d r s b
  have hs := h.positive.le
  have hb := h.scene.early.1.le
  have hr : 0 < r := by have := h.scene.wide;have := h.length;omega
  have ha : 0 ≤ levelPrice (Nat.log 2 L) r := by unfold levelPrice; positivity
  have hq := qRate_ge d r hs hb
  have ht' (e) : q*|t*delta G e| ≤ 1/256 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.gauge.bound hr e) (abs_nonneg _)) (zero_le_one.trans hq)).trans ht
  have hw := tilted_flow h.hL h.scene.rate.1 h.fast h.gauge h.scene.close
    (calm_flow hc) (h.slope F)
  have hp := h.period hq ht' hf
  have he := h.total F
  have hu := (total_bill (q:=q) (d:=d) (t:=t) hr h.gauge E W).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)) _)
  rw [← mul_assoc (6:ℝ)] at hu
  have hi := balance hs ha (aggregate_pos d r hs hb)
    (sum_nonneg fun _ _ => deposit_pos h.scene.rate.1)
    (sum_nonneg fun _ _ => h.slope F |>.pos _) (norm2_pos W) rfl he hw
    (deposit_le G t h.scene.rate.1 F B (l++u)) (hp.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hu (by positivity)) _))
  have hm : norm2 W ≤ vol (4*r) * norm2 (Turns.gate (Relax.area B p d l u r) *ᵥ F) := by
    rw [norm2_eq,norm2_eq,l2_sq,l2_sq]
    have ht₁ := Relax.area_mass h.scene h.length le_rfl h.tower (fun i => sq_nonneg (F i))
    simp only [Turns.gate_mul,ite_pow,show (0:ℝ)^2=0 by norm_num,
      ← sum_filter,filter_mem_eq_inter,univ_inter]
    exact ht₁
  rw [lossPrice,mul_assoc]
  linarith only [hi,mul_le_mul_of_nonneg_left hm (leakage_pos (L:=L) (r:=r) hs ha
    (abs_nonneg t) (aggregate_pos d r hs hb))]

end Dyson.Core.Shelter
