module
public import Dyson.Energy.Entropy

@[expose] public section
noncomputable section
namespace Dyson.Energy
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

theorem estimate_abs (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (A : Rewards L)
    (hm : m ≤ n) (θ : ℝ) (hv : 2*exp (-t) ≤ K) :
    θ*team μ n hh (fun a => |driftNet μ A a.2 (a.1.take m)|) ≤
      K*Gas.vol L+t*team μ n hh (fun a => (a.2.card:ℝ))+
        θ^2*team μ n hh (fun a => budget μ A a.2 (a.1.take m))+1 := by
  let f (a : Play L) := θ*|driftNet μ A a.2 (a.1.take m)|-θ^2*budget μ A a.2 (a.1.take m)-1
  have he (B : Finset (Site L)) : μ.run n (fun r => exp (f (r,B))) ≤ 1 := by
    rw [← Nat.add_sub_of_le hm,Mesh.join]
    have hv := div_le_div_of_nonneg_right
      (add_le_add (martingale μ A B θ m) (martingale μ A B (-θ) m)) (exp_pos 1).le
    rw [← Avg.add,← Avg.div] at hv
    apply le_trans _ (hv.trans ((div_le_iff₀ (exp_pos _)).mpr (by
      rw [one_mul];exact add_one_le_exp 1)))
    apply μ.compare;intro r hr
    simp only [f,← hr,List.take_left,Avg.const,exp_sub _ 1,neg_sq]
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    rcases le_total 0 (driftNet μ A B r) with he|he
    · rw [abs_of_nonneg he];exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos he,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have ht := entropy μ n hh f hv he
  simp only [f,Avg.sub,Avg.scale,Avg.const] at ht
  linarith only [ht]

theorem set_card (S : Finset (Site L)) :
    (S.card:ℝ) = ∑ i, Ledger.one (i ∈ S) := by
  have he (i : Site L) : Ledger.one (i ∈ S) = if i ∈ S then (1:ℝ) else 0 := by
    unfold Ledger.one;split_ifs <;> rfl
  simp only [he,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem size_bound (hj : Joint G₁ hh) :
    G₁.lot hh (fun a => (a.2.card:ℝ)) ≤ Gas.vol L*Census.cost s := by
  simp only [set_card,Avg.sum]
  apply (sum_le_card_nsmul _ _ (Census.cost s) (fun x _ => by simpa using hj {x})).trans_eq
  rw [card_univ,nsmul_eq_mul]

def priorCost (s : ℝ) := 2/s^(2:ℝ) + (2*log s)*Census.cost s

theorem prior_order : Size (-(3/2)) priorCost :=
  ((((Size.const _).div 2).weaken (by norm_num : (0:ℝ)-2 ≤ -(3/2)))).sum
    ((((Size.const _).prod Size.log).mul cost_size).weaken (by norm_num))

theorem choice (hs : 0 < s) : 2*exp (-(2*log s)) ≤ 2/s^(2:ℝ) := by
  rw [exp_neg,mul_comm (2:ℝ) (log _),← rpow_def_of_pos hs,div_eq_mul_inv]

end Dyson.Energy
