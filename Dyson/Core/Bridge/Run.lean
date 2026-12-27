module
public import Dyson.Core.Bridge.Outlay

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
variable {i : Ω} {δ : ℝ}
variable {ϑ : ℝ}


def tooMany (n : ℕ) (l : Strip L) := n < marks l

structure Run (a : Trial (Site L) Ω) (t w : Ω → Strip L)
    (d k n : ℕ) (s b p z ρ τ : ℝ) : Prop extends Setup L d k n s b p z where
  tests : Tests a z p d t w ρ
  charge : (tax d:ℝ)*ρ^27*thinTax ≤ 1
  whole : Program p a (fun i => t i ++ w i)
  initial : ∀ i, edges (t i) = rounds L k
  length : ∀ i, edges (t i ++ w i) = rounds L n
  pos : 0 < τ
  q : 1-z = τ^2
  rare : prob a z (fun i _ => tooMany n (t i ++ w i)) ≤ τ

def valAt (a : Trial (Site L) Ω) (z : ℝ) (f : Site L → ℝ) : Meter L Ω :=
  fun i B => profile B z (fieldKernel a i B) f

def heatLoss (a : Trial (Site L) Ω) (s b z : ℝ) (f : Site L → ℝ) : Meter L Ω :=
  fun i B => level s b (fieldKernel a i B) (valAt a z f i B)

def expenseBound (s b : ℝ) := 4/openFloor s b

variable (h : Run a₀ t w d k n s b p z ρ τ)

include h
theorem Run.carrier (hi : active a₀ i B) : stopAt B (t i++w i) = B :=
  (h.whole.last B i).trans hi.2.1

theorem Run.flow (hi : active a₀ i B) : Flow B B (fieldKernel a₀ i B) := by
  have hh := carry_flow h.rate B (t i++w i)
  rw [h.carrier hi] at hh
  rwa [h.whole.reveal]

theorem Run.scene (hi : active a₀ i B) (hm : ¬tooMany n (t i ++ w i)) :
    Scene B (t i) (w i) d k n s b p z :=
  ⟨h.toSetup,h.initial i,h.length i,h.carrier hi,le_of_not_gt hm⟩

theorem Run.abs (hf : ∀ x, |f x| ≤ 1) (hi : active a₀ i B) (x : Site L) :
    |valAt a₀ z f i B x| ≤ 1 := profile_abs (h.flow hi) h.field hf _

theorem Run.nonneg : 0 ≤ expenseBound s b := div_nonneg (by norm_num) (open_pos _ h.early.1).le

theorem Run.energy_nonneg (f : Site L → ℝ) (i B) (hi : active a₀ i B) (x) :
    0 ≤ heatLoss a₀ s b z f i B x :=
  div_nonneg (drift_pos (h.flow hi).forward _ _) (open_pos _ h.early.1).le

theorem Run.energy (hf : ∀ x, |f x| ≤ 1) :
    amount a₀ z (heatLoss a₀ s b z f) ≤ expenseBound s b * τ^2*(L:ℝ)^3 := by
  apply le_trans _ (assess_const a₀ ∅ h.tests.field _).le
  refine assess_mono _ _ h.tests.field fun i B hi => ?_
  have hk : Full (fieldKernel a₀ i B) := by rw [h.whole.reveal]; exact carry_full _ _ _
  have hh := drift_sum (h.flow hi) hk h.field hf
  simp only [heatLoss,level,← Finset.sum_div]
  rw [volume,Nat.cast_pow,h.q] at hh
  apply (div_le_div_of_nonneg_right hh (open_pos _ h.early.1).le).trans_eq
  rw [expenseBound]; ring

theorem Run.time_charge (r : ℕ) :
    amount a₀ z (fun i B => excursion z r (green a₀ z i B)) ≤
      2*τ^2 * vol (2*r) * (L:ℝ)^3 := by
  have hg (i B) (hi : active a₀ i B) (x) : 0 ≤ green a₀ z i B x x :=
    res_positive (h.flow hi).forward h.field _ _
  have hm := amount_local a₀ z (fun i B x => green a₀ z i B x x)
    (fun x => assess_diag h.whole.pure h.field x)
  change amount a₀ z (fun i B x => excursion z r (green a₀ z i B) x) ≤ _
  simp only [excursion,h.q,amount_scale]
  rw [mul_assoc (2*τ^2)]
  rw [one_mul] at hm
  exact mul_le_mul_of_nonneg_left ((amount_ball h.tests.field (2*r) hg).trans
    (mul_le_mul_of_nonneg_left hm (vol_pos _).le)) (by positivity)

def fault (p : ℝ) (d n r : ℕ) (t w : Ω → Strip L) : Meter L Ω :=
  fun i B x => 2*(signOf (tooMany n (t i ++ w i)) + signOf (Fails B p d (t i) (w i) x r))

omit h in
theorem fault_nonneg (i : Ω) (B : Finset (Site L)) (x : Site L) :
    0 ≤ fault p d n r t w i B x :=
  mul_nonneg (by norm_num) (add_nonneg (flag_nonneg _) (flag_nonneg _))

theorem Run.fault (hr : 20*d ≤ r) (hl : 3*r < L) (hg : 1 ≤ τ*r^29) :
    amount a₀ z (Bridge.fault p d n r t w) ≤
      2*(1+penalty d)*τ*(L:ℝ)^3 := by
  have hd := h.wide
  have hr' : 0 < r := by omega
  apply amount_local
  intro x
  have hf : prob a₀ z (fun i B => Fails B p d (t i) (w i) x r) ≤ penalty d * τ := by
    rw [← mul_le_mul_iff_left₀ (show 0 < (r:ℝ)^29 by positivity)]
    apply (h.tests.bad hl hr h.charge x).trans
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by unfold penalty; positivity) hg
  simp only [Bridge.fault,assess_scale,assess_add]
  apply (mul_le_mul_of_nonneg_left (add_le_add h.rare hf) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end Dyson.Core.Bridge
