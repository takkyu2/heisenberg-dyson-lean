module
public import Dyson.Census.Control

@[expose] public section
noncomputable section
namespace Dyson.Palm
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

open Core.Revelation

def contains (S B : Finset α) := Ledger.one (S ⊆ B)

theorem included {X : Lift α} {S : Finset α} {T : Finset (Cycle X)}
    (hs : S ⊆ sites X T) : S.image (orbit X) ⊆ T := by
  intro y hy;obtain ⟨i,hi,rfl⟩ := mem_image.mp hy;exact mem_sites.mp (hs hi)

theorem count_le (X : Lift α) (S : Finset α) (T : Finset (Cycle X)) :
    (∑ _ ∈ T.powerset, contains S (sites X T)) ≤
    2^S.card * ∑ D ∈ T.powerset, contains S (sites X D) := by
  have hn (D) : 0 ≤ contains S (sites X D) := one_nn _
  have hh : 0 ≤ ∑ D ∈ T.powerset, contains S (sites X D) := sum_nonneg fun _ _ => hn _
  by_cases hs : S ⊆ sites X T
  · let P := S.image (orbit X)
    have hp : P ⊆ T := included hs
    have ha : ∑ _ ∈ (T \ P).powerset, (1:ℝ) ≤ ∑ D ∈ T.powerset, contains S (sites X D) := by
      let f := fun D : Finset (Cycle X) => P ∪ D
      have he : (T \ P).powerset.image f ⊆ T.powerset := by
        intro D hD;obtain ⟨U,hu,rfl⟩ := mem_image.mp hD
        exact mem_powerset.mpr (union_subset hp ((mem_powerset.mp hu).trans sdiff_subset))
      have hi : Set.InjOn f ↑(T \ P).powerset := by
        have hf (D : Finset (Cycle X)) (hd : D ∈ (T \ P).powerset) : f D \ P = D := by
          ext i
          by_cases h : i ∈ P
          · have hh' : i ∉ D := fun he => (mem_sdiff.mp (mem_powerset.mp hd he)).2 h
            simp [h,hh']
          simp [h,f]
        intro D hd E he hx;rw [← hf D hd,hx,hf E he]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun D => contains S (sites X D))
        he (fun _ _ _ => hn _))
      rw [sum_image hi];apply sum_le_sum;intro D _
      have hd : S ⊆ sites X (f D) :=
        fun _ ht => mem_sites.mpr (mem_union_left _ (mem_image_of_mem (orbit X) ht))
      simp [contains,Ledger.one,hd]
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
    simp only [contains,Ledger.one,ite_eq_left hs,sum_const,card_powerset,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,mul_one,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by
      have he : P.card ≤ S.card := card_image_le
      rw [card_sdiff_of_subset hp];have := card_le_card hp;omega)
  simpa [contains,Ledger.one,hs] using (show 0 ≤ (2:ℝ)^S.card *
    ∑ D ∈ T.powerset, contains S (sites X D) by positivity)

theorem duet_bound (X : Lift α) (S : Finset α) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    duet X z 0 (fun B _ => contains S B) ≤
      2^S.card * duet X z 0 (fun _ D => contains S D) := by
  simp only [duet,sum_closed,inside_sum,bet,zero_mul,exp_zero,mul_one,← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply sum_le_sum;intro T _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (count_le X S T) (mul_nonneg (pow_nonneg hz.1 _)
    (vacancy_pos X hz (sites_closed X T)))

end Dyson.Palm
