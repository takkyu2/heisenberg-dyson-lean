module
public import Dyson.Truncate.Select

@[expose] public section
noncomputable section
namespace Dyson.Truncate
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
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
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
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}

theorem jumps_exp (μ : Mesh L) (n : ℕ) (x : Site L) :
    μ.run n (fun r => exp (jumps x r)) ≤ exp (54*(n*μ.d)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Mesh.front]
    simp only [Cuts.jumps_cons,exp_add,Avg.scale]
    apply le_trans (b:=μ.atom (fun c => exp (strike c x)*exp (54*(n*μ.d))))
    · apply Avg.mono;intro c;gcongr;apply ih
    rw [Avg.mul,Nat.cast_succ,show 54*(((n:ℝ)+1)*μ.d) = 54*μ.d+54*(n*μ.d) by ring,exp_add]
    gcongr
    have hh := Cuts.exp_strike μ x;rw [Avg.sub,Avg.const] at hh
    exact (sub_le_iff_le_add.mp hh).trans (add_one_le_exp _)

def fourth (s : ℝ) := (972*s)^4 + (2*(4:ℝ))^4

theorem fourth_size : Size 4 fourth := by
  apply Size.weaken ((((Size.const _).mul Size.id).pow 4).add (Size.const _))
  norm_num

theorem free_fourth (μ : Mesh L) (ht : n*μ.d ≤ s) (x : Site L) :
    μ.run n (fun r => (jumps x r)^4) ≤ fourth s := by
  have hd := μ.hd
  have he := (μ.run n).mono fun r =>
    Speed.power_cost (Cuts.jumps_nn x r) (show 0 ≤ 54*(n*μ.d) by positivity) 4
  simp only [Avg.add,Avg.const,Avg.scale,Nat.cast_ofNat] at he
  apply he.trans;apply add_le_add
  · gcongr ?_ ^ 4;linarith [show 0 ≤ n*μ.d by positivity]
  apply (mul_le_mul_of_nonneg_left (jumps_exp μ n x)
    (by positivity : 0 ≤ (2*(4:ℝ))^4 * exp (-(54*(n*μ.d))))).trans_eq
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem prefix_fourth (hm : Slow μ) (hh : 0 ≤ h) (ht : n*μ.d ≤ s) (m : ℕ) (x : Site L) :
    paintLaw μ n h (fun r => (jumps x (r.take m))^4) ≤ fourth s := by
  have hd := μ.hd
  have ha := Speed.bill hm hh n x 4;rw [Nat.cast_ofNat] at ha
  apply le_trans _ (ha.trans (show _ ≤ fourth s by unfold fourth;gcongr))
  apply Avg.mono;intro r;apply pow_le_pow_left₀ (Cuts.jumps_nn ..)
  apply (Speed.jumps_bound μ ..).trans
  simpa using Speed.left μ (r.take m) (r.drop m) x

theorem compare (μ : Mesh L) (n : ℕ) (h : ℝ) (hp : ∀ r, r.length = n → F r ≤ G r) :
    paintLaw μ n h F ≤ paintLaw μ n h G := by
  change _ / total _ _ _ ≤ _ / total _ _ _
  apply div_le_div_of_nonneg_right _ (Screen.total_pos μ n h).le
  apply Mesh.compare;intro r hr
  exact mul_le_mul_of_nonneg_left (hp r hr) (zero_le_one.trans (lower_one ..))

def cost4 (s : ℝ) := 10^6*(1+s^4+fourth s)
theorem cost4_size : Size 4 cost4 := by
  apply Size.weaken ((Size.const _).mul (((Size.const _).add (Size.id.pow 4)).add fourth_size))
  norm_num

theorem single_bound (hd : duration μ r ≤ s) (x y : Site L) :
    (fee μ x r)^2 ≤ 10^6*(1+s^4+(jumps x r)^4) ∧
    (wind μ {x} r y)^4 ≤ 10^6*(1+s^4+(jumps x r)^4) := by
  let t := max 1 (max s (jumps x r))
  have ht : 1 ≤ t := le_max_left ..;have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h1 : s ≤ t := (le_max_left ..).trans (le_max_right ..)
  have h2 : jumps x r ≤ t := (le_max_right ..).trans (le_max_right ..)
  have ht4 : t^4 ≤ 1+s^4+(jumps x r)^4 := by
    unfold t;rw [max_def,max_def];split_ifs <;>
      nlinarith [show 0 ≤ s^4 by positivity,show 0 ≤ jumps x r ^4 by positivity]
  have h3 : tally μ {x} r ≤ 8*t := by
    rw [Cuts.tally_eq,card_singleton,Nat.cast_one,sum_singleton];linarith
  have h4 : |fee μ x r| ≤ 8*t*(66*t) := by
    apply (absolute ..).trans;apply mul_le_mul h3 _ _ (by positivity)
    · unfold ceiling;linarith
    have := Cuts.tally_nn μ {x} r;unfold ceiling;positivity
  have h5 : |wind μ {x} r y| ≤ 16*t := (point ..).trans (by linarith)
  constructor
  · rw [← sq_abs];apply (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans
    linarith [show 0 ≤ t^4 by positivity]
  rw [← Even.pow_abs (show Even 4 by decide)]
  apply (pow_le_pow_left₀ (abs_nonneg _) h5 4).trans
  linarith [show 0 ≤ t^4 by positivity]

end Dyson.Truncate
