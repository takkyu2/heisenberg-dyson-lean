module
public import Dyson.Core.Bridge.Run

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


def proxy (a : Trial (Site L) Ω) (t w : Ω → Strip L) (p z : ℝ) (d r : ℕ)
    (f : Site L → ℝ) : Meter L Ω :=
  fun i B => smooth B p d (t i) (w i) r (valAt a z f i B)

def cost (a : Trial (Site L) Ω) (t w : Ω → Strip L) (d n r : ℕ)
    (s b p z τ : ℝ) (f : Site L → ℝ) : Meter L Ω :=
  fun i B x => scaleSum B p d (t i) (w i) τ (heatLoss a s b z f i B) x r +
    fault p d n r t w i B x

def loss (a : Trial (Site L) Ω) (t w : Ω → Strip L) (d n r : ℕ)
    (s b p z : ℝ) (f : Site L → ℝ) : Meter L Ω :=
  fun i B x => buffer d r (heatLoss a s b z f i B) x + excursion z r (green a z i B) x +
    fault p d n r t w i B x

def Cgrad (s b : ℝ) (d : ℕ) :=
  series*baseBill d (expenseBound s b) + 2*(1+penalty d)
def Closs (s b : ℝ) (d : ℕ) :=
  onceBill d (expenseBound s b) + 250 + 2*(1+penalty d)

theorem split_fault (h : Run a₀ t w d k n s b p z ρ τ)
    (hi : active a₀ i B) (x : Site L) (r : ℕ) :
    2 ≤ fault p d n r t w i B x ∨
      (Scene B (t i) (w i) d k n s b p z ∧ ¬Fails B p d (t i) (w i) x r) := by
  by_cases hm : tooMany n (t i ++ w i)
  · left; rw [fault,signOf,ite_eq_left hm]
    linarith [flag_nonneg (Fails B p d (t i) (w i) x r)]
  by_cases hn : Fails B p d (t i) (w i) x r
  · left; simp [fault,signOf,hn,hm]
  exact Or.inr ⟨h.scene hi hm,hn⟩

variable (h : Run a₀ t w d k n s b p z ρ τ)
include h

theorem Run.proxy_abs (hf : ∀ x, |f x| ≤ 1) (hi : active a₀ i B) (r : ℕ) (x : Site L) :
    |proxy a₀ t w p z d r f i B x| ≤ 1 := h.abs hf hi _

theorem Run.grade (hr : 20*d ≤ r) (hf : ∀ x, |f x| ≤ 1)
    (hi : active a₀ i B) (he : Near x y 1) :
    |proxy a₀ t w p z d r f i B x - proxy a₀ t w p z d r f i B y| ≤
      cost a₀ t w d n r s b p z τ f i B x := by
  rw [cost]
  rcases split_fault h hi x r with ht|⟨hg,hn⟩
  · apply le_add_of_nonneg_of_le (scale_pos h.pos.le (h.energy_nonneg f i B hi) _ _ _ _ _ _ _)
    exact (abs_sub _ _).trans ((add_le_add (h.proxy_abs hf hi r x) (h.proxy_abs hf hi r y)).trans
      (by linarith))
  apply le_add_of_le_of_nonneg _ (fault_nonneg _ _ _)
  rw [heatLoss,h.whole.reveal]
  exact hg.stages h.pos hr he hn _

theorem Run.distance (hr : 20*d ≤ r) (hf : ∀ x, |f x| ≤ 1)
    (hi : active a₀ i B) (hx : x ∉ B) :
    |valAt a₀ z f i B x - proxy a₀ t w p z d r f i B x| ≤
      loss a₀ t w d n r s b p z f i B x := by
  rw [loss]
  rcases split_fault h hi x r with ht|⟨hg,hn⟩
  · apply le_add_of_nonneg_of_le (add_nonneg (buffer_pos _ _ _ _)
      (excursion_pos (fun _ => res_positive (h.flow hi).forward h.field _ _) h.field.2.le _ _))
    exact (abs_sub _ _).trans ((add_le_add (h.abs hf hi x) (h.proxy_abs hf hi r x)).trans
      (by linarith))
  apply le_add_of_le_of_nonneg _ (fault_nonneg _ _ _)
  have hu : Tower (Safe B p d (t i) (w i)) x r r := fun j hj hk => by
    obtain rfl := le_antisymm hj hk
    exact not_not.mp hn
  unfold proxy heatLoss valAt green
  rw [h.whole.reveal]
  exact hg.bypass (by omega) hu hf hx

theorem Run.cost_pos (f : Site L → ℝ) (r : ℕ) (hi : active a₀ i B) (x : Site L) :
    0 ≤ cost a₀ t w d n r s b p z τ f i B x :=
  add_nonneg (scale_pos h.pos.le (h.energy_nonneg f i B hi) _ _ _ _ _ _ _) (fault_nonneg _ _ _)

theorem Run.loss_pos (f : Site L → ℝ) (r : ℕ) (hi : active a₀ i B) (x : Site L) :
    0 ≤ loss a₀ t w d n r s b p z f i B x :=
  add_nonneg (add_nonneg (buffer_pos _ _ _ _)
    (excursion_pos (fun _ => res_positive (h.flow hi).forward h.field _ _) h.field.2.le _ _))
      (fault_nonneg _ _ _)

theorem Run.grade_sum (hr : 20*d ≤ r) (hl : 3*r < L) (hg : 1 ≤ τ*r^29)
    (hf : ∀ x, |f x| ≤ 1) :
    amount a₀ z (cost a₀ t w d n r s b p z τ f) ≤ Cgrad s b d * τ*(L:ℝ)^3 := by
  unfold cost
  rw [amount_add]
  exact (add_le_add (h.tests.outlay hl h.charge h.pos (h.energy_nonneg _) h.nonneg (h.energy hf))
    (h.fault hr hl hg)).trans_eq (by rw [Cgrad]; ring)

theorem Run.τ_le : τ ≤ 1 := by nlinarith [h.q,h.field.1]

theorem Run.distance_sum (hr : 20*d ≤ r) (hl : 3*r < L) (hg : 1 ≤ τ*r^29)
    (hf : ∀ x, |f x| ≤ 1) :
    amount a₀ z (loss a₀ t w d n r s b p z f) ≤ Closs s b d * τ*r^11*(L:ℝ)^3 := by
  have hd := h.wide
  have hr' : 0 < r := by omega
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have hp := h.pos
  have he : 2*τ^2*vol (2*r) ≤ 250*τ*r^11 := by
    have hv : vol (2*r) ≤ 125*(r:ℝ)^3 := by
      have hh := vol_scale hr' 2
      norm_num at hh; exact hh
    have hh : τ^2 ≤ τ := by nlinarith [h.τ_le]
    have hi := mul_le_mul hh (hv.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (by decide : 3 ≤ 11)) (by norm_num))) (vol_pos _).le hp.le
    linarith
  have hh := (h.time_charge r).trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hm : 2*(1+penalty d)*τ ≤ 2*(1+penalty d)*τ*r^11 :=
    le_mul_of_one_le_right (by unfold penalty; positivity) (one_le_pow₀ h1)
  have hk := (h.fault hr hl hg).trans (mul_le_mul_of_nonneg_right hm (by positivity))
  unfold loss
  rw [amount_add,amount_add]
  exact (add_le_add (add_le_add (amount_buffer h.tests.field hr' h.pos
    (h.energy_nonneg _) h.nonneg (h.energy hf)) hh) hk).trans_eq (by unfold Closs; ring)

end Dyson.Core.Bridge
