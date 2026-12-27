module
public import Dyson.Shell.Stack

@[expose] public section
noncomputable section
namespace Dyson.Shell
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}

variable {P : Play L → ℕ → Prop}

def anomaly (C s : ℝ) := √(premium C s) * √(625*(8+Palm.charge s 4))
def offset (C s : ℝ) := 8*square s s + anomaly C s
def cover (s : ℝ) := 2*size s^2*budget s

theorem anomaly_fast (hc : 0 < C) : Fast (anomaly C) :=
  (premium_fast hc).root.mul (((Size.const _).mul
    ((Size.const _).add (charge_size 4))).root)

theorem offset_order (hc : 0 < C) : Size (-4) (offset C) := by
  have hq : Size (-4) (fun s => 2*size s^2/s^4) := by
    apply (((Size.const 2).prod (size_order.power 2)).div 4).weaken
      (by norm_num : (0:ℝ)-4 ≤ -4) |>.congr
    filter_upwards with s;rw [rpow_ofNat]
  have ht : Fast (fun s => 32*tiny s^2) := by
    simpa only [sq] using (small.mul (small 0)).const 32
  exact (((Size.const _).mul ((ht (-4)).sum hq)).weaken (by norm_num)).sum
    (anomaly_fast hc _)

theorem cover_order : Size 0 cover :=
  ((Size.const _).prod (size_order.power _)).prod budget_order

theorem offset_nn (C s : ℝ) : 0 ≤ offset C s := by
  have := square_nn s s;unfold offset anomaly;positivity

theorem cover_nn (s : ℝ) : 0 ≤ cover s := by have := budget_nn s;unfold cover;positivity

theorem spoiled (h : View G₁ hh C m W₁)
    (hv : ∀ a, |V a| ≤ 1 + 4*Speed.bound G₁.p (a.1.take m) x) (i : Site L) :
    G₁.lot hh (fun a => W₁ a.1*(Ledger.one (¬proficient G₁.p s m i a)*V a^2)) ≤
      anomaly C s := by
  have hf : G₁.lot hh (fun a => W₁ a.1*((V a^2)^2)) ≤ 625*(8+Palm.charge s 4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h.few (h.bill x 4)) (by norm_num))
    rw [← Avg.add,← Avg.scale]
    apply Avg.mono;intro a
    rw [← pow_mul]
    apply (mul_le_mul_of_nonneg_left (fourth (hv a) (Speed.bound_nn ..)) (h.nn _)).trans_eq
    ring
  have he (p : Prop) : Ledger.one p ^ 2 = Ledger.one p := by unfold Ledger.one;split <;> norm_num
  have hg : G₁.lot hh (fun a => W₁ a.1*(Ledger.one (¬proficient G₁.p s m i a))^2) ≤ premium C s := by
    simp only [he];exact h.risk i
  exact weighted (fun a => h.nn a.1) hg hf

theorem average (h : View G₁ hh C m W₁) (hs : Scope s)
    (hv : ∀ a, |V a| ≤ 1 + 4*Speed.bound G₁.p (a.1.take m) x)
    (hc : 0 ≤ K)
    (hd : ∀ R, G₁.lot hh (fun a => W₁ a.1*Ledger.one (P a R)) ≤ population R*K)
    (ht : ∀ a, proficient G₁.p s m i a → quiet s (V a) (P a))
    (hg : ∀ a, ∀ k, k < j → ¬P a (2^k)) :
    G₁.lot hh (fun a => W₁ a.1*V a^2) ≤ offset C s + cover s*K/2^j := by
  have he := add_le_add (add_le_add (mul_le_mul_of_nonneg_right h.few (square_nn s s))
    (spoiled h hv i)) (mul_le_mul_of_nonneg_left (stack hc hd j s)
      (show 0 ≤ 2*size s^2 by positivity))
  rw [← Avg.mul,← Avg.scale,← Avg.add,← Avg.add] at he
  apply le_trans _ (he.trans_eq (by unfold offset cover;ring))
  apply Avg.mono;intro a
  rw [mul_left_comm (2*size s^2),← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nn _)
  by_cases hv : proficient G₁.p s m i a
  · rw [Ledger.one,ite_eq_right (not_not.mpr hv),zero_mul,add_zero]
    exact sum_bound hs (ht a hv) (hg a)
  rw [Ledger.one,ite_eq_left hv,one_mul]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (square_nn ..))
    (mul_nonneg (by positivity) (disks_nn ..))

end Dyson.Shell
