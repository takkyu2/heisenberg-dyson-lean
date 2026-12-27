module
public import Dyson.Shell.Rings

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

variable {β : Type} {ν : Avg β} {W₂ : β → ℝ} {P : β → ℕ → Prop}

def budget (s : ℝ) := 27*(height s+1:ℝ)

theorem budget_order : Size 0 budget := (Size.const _).prod (height_size.sum (Size.const _))
theorem budget_nn (s : ℝ) : 0 ≤ budget s := by unfold budget;positivity

theorem cell (hk : j ≤ k) (hc : 0 ≤ C) :
    population (2^k)*C/(2:ℝ)^(4*k) ≤ 27*C/2^j := by
  have ha := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)
  have hb : population (2^k) ≤ (3*(2:ℝ)^k)^3 := by
    unfold population;push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [ha]) _
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hc) (by positivity)).trans
  rw [Nat.mul_comm 4,pow_mul]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk))
  field_simp;norm_num;exact le_of_eq (mul_comm _ _)

theorem stack (hs : 0 ≤ C)
    (h : ∀ R, ν (fun a => W₂ a*Ledger.one (P a R)) ≤ population R * C)
    (j : ℕ) (s : ℝ) :
    ν (fun a => W₂ a*disks (P a) j (height s)) ≤ budget s*C/2^j := by
  simp only [disks,Finset.mul_sum,← mul_div_assoc,Avg.sum,Avg.div]
  apply (sum_le_card_nsmul _ _ (27*C/2^j)
    (fun k hk => (div_le_div_of_nonneg_right (h _) (by positivity)).trans
      (cell (mem_Ico.mp hk).1 hs))).trans
  rw [nsmul_eq_mul,Nat.card_Ico,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : ((↑(height s+1-j):ℝ)) ≤ (height s:ℝ)+1 := by
    exact_mod_cast Nat.sub_le (height s+1) j
  exact (mul_le_mul_of_nonneg_right he (show 0 ≤ 27*C by positivity)).trans_eq
    (by unfold budget;ring)

theorem weighted {f g : β → ℝ} {X Y : ℝ} (hw : ∀ a, 0 ≤ W₂ a)
    (hx : ν (fun a => W₂ a * f a ^2) ≤ X) (hy : ν (fun a => W₂ a * g a ^2) ≤ Y) :
    ν (fun a => W₂ a * (f a*g a)) ≤ √X * √Y := by
  have he (a) : √(W₂ a)*f a * (√(W₂ a)*g a) = W₂ a * (f a*g a) := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hw _)]
  have hf := Shelves.schwarz ν (fun a => √(W₂ a)*f a) (fun a => √(W₂ a)*g a)
    (X:=X) (Y:=Y)
  simp only [he,mul_pow,Real.sq_sqrt (hw _)] at hf
  exact hf hx hy

theorem fourth (ht : |t| ≤ 1+4*d) (_hd : 0 ≤ d) : t^4 ≤ 625*(1+d^4) := by
  have hx : |t|^4 = t^4 := by rw [show 4 = 2*2 by decide,pow_mul,pow_mul (t:ℝ),sq_abs]
  rw [← hx]
  by_cases he : d ≤ 1
  · apply (pow_le_pow_left₀ (abs_nonneg _) (show |t| ≤ 5 by linarith) 4).trans
    nlinarith [show 0 ≤ d^4 by positivity]
  apply (pow_le_pow_left₀ (abs_nonneg _) (show |t| ≤ 5*d by linarith) 4).trans
  linarith

end Dyson.Shell
