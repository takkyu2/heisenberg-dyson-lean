module
public import Dyson.Palm.View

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

def size (s : ℝ) := 1 + 4*strength s + 8*influence s
def square (s : ℝ) (t : ℝ) := 32*tiny s^2+2*size s^2/t^4

theorem size_nn (s : ℝ) : 0 ≤ size s := by
  have := strength_nn s;have := influence_nn s;unfold size;positivity

theorem square_nn (s t : ℝ) : 0 ≤ square s t := by unfold square;positivity

theorem size_order : Size 0 size :=
  ((Size.const _).sum ((Size.const _).prod strength_size)).sum
    ((Size.const _).prod influence_size)

def disks (O : ℕ → Prop) (j n : ℕ) :=
  ∑ k ∈ Ico j (n+1), Ledger.one (O (2^k))/(2:ℝ)^(4*k)

theorem disks_nn (O : ℕ → Prop) (j n : ℕ) : 0 ≤ disks O j n :=
  sum_nonneg fun _ _ => div_nonneg (one_nn _) (by positivity)

theorem disks_ge (hk : j ≤ k) (hn : k ≤ n) (h : O (2^k)) :
    1/(2:ℝ)^(4*k) ≤ disks O j n := by
  have he : k ∈ Ico j (n+1) := mem_Ico.mpr ⟨hk,by omega⟩
  simpa only [Ledger.one,ite_eq_left h,disks] using single_le_sum
    (f:=fun i => Ledger.one (O (2^i))/(2:ℝ)^(4*i))
    (fun _ _ => div_nonneg (one_nn _) (by positivity)) he

def quiet (s v : ℝ) (O : ℕ → Prop) :=
  |v| ≤ 1+4*strength s ∧ ∀ R, ¬ O R → |v| ≤ 2*effect s R

theorem quiet.at_ring (hs : quiet s t O)
    (hk : k = 0 ∨ ∃ m : ℕ, k=m+1 ∧ ¬ O (2^m)) :
    |t| ≤ 4*tiny s + size s/(2:ℝ)^(2*k) := by
  have hv := strength_nn s;have hu := influence_nn s;have := tiny_nn s
  rcases hk with rfl|⟨m,rfl,hm⟩
  · norm_num [size];linarith [hs.1]
  have he := hs.2 _ hm
  rw [effect] at he;push_cast at he
  have hm := div_le_div_of_nonneg_left hu (show 0 < ((2:ℝ)^m)^2 by positivity)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2)
  rw [Nat.mul_comm 2, pow_mul,pow_succ (2:ℝ) m,mul_pow]
  have hz : 2*(influence s/((2:ℝ)^m)^2) ≤ size s/(((2:ℝ)^m)^2*2^2) := by
    field_simp;unfold size;linarith
  linarith only [he,hm,hz]

theorem ring_squared (ht : |t| ≤ 4*tiny s+size s/d^2) :
    t^2 ≤ square s d := by
  have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at he
  unfold square
  have hv := sq_nonneg (4*tiny s-size s/d^2)
  rw [add_sq,div_pow,← pow_mul] at he
  rw [sub_sq,div_pow,← pow_mul] at hv
  norm_num at he hv
  rw [mul_div_assoc];linarith only [he,hv]

theorem sum_bound (hs : Scope s) (hv : quiet s t O)
    (hh : ∀ k, k < j → ¬ O (2^k)) :
    t^2 ≤ square s s + 2*size s^2*disks O j (height s) := by
  have ht := zero_lt_one.trans_le hs.one
  by_cases he : ∃ k ≤ height s, O (2^k)
  · let m := Nat.find he
    obtain ⟨hm,ho⟩ := Nat.find_spec he
    have hj : j ≤ m := le_of_not_gt fun h => hh m h ho
    have hr : m = 0 ∨ ∃ k : ℕ, m=k+1 ∧ ¬ O (2^k) := by
      by_cases hr : m = 0
      · exact Or.inl hr
      refine Or.inr ⟨m-1,by omega,fun hx => ?_⟩
      have hn : m ≤ height s := hm
      exact (Nat.find_min he (show m-1 < m by omega)) ⟨by omega,hx⟩
    have ha := hv.at_ring hr
    rw [Nat.mul_comm 2,pow_mul] at ha
    apply (ring_squared ha).trans
    have hb := mul_le_mul_of_nonneg_left (disks_ge hj hm ho) (show 0 ≤ 2*size s^2 by positivity)
    rw [← mul_div_assoc,mul_one,Nat.mul_comm 4,pow_mul] at hb
    unfold square
    exact add_le_add (le_add_of_nonneg_right (by positivity)) hb
  have hn := hv.2 (2^height s) (fun hp => he ⟨_,le_rfl,hp⟩)
  rw [effect] at hn;push_cast at hn
  have hi := influence_nn s
  have hd := div_le_div_of_nonneg_left hi (show 0 < s^2 by positivity)
    (pow_le_pow_left₀ ht.le (show s ≤ 1+(2:ℝ)^height s by linarith only [hs.time]) 2)
  have hv' : 2*influence s ≤ size s := by unfold size;linarith [strength_nn s]
  have hm := div_le_div_of_nonneg_right hv' (sq_nonneg s)
  rw [mul_div_assoc] at hm
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (disks_nn ..))
  apply ring_squared;linarith only [hm,hn,hd]

end Dyson.Shell
