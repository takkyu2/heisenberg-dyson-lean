module
public import Dyson.Census.Marked

@[expose] public section
noncomputable section
namespace Dyson.Census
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

def ways (Z : Finset (Site L)) : ℕ → Finset (Site L) → Finset (Site L) → ℝ
  | 0, D, B => Ledger.one (D ⊆ B)
  | k+1, D, B => ∑ x ∈ Z \ D, ways Z k (insert x D) B

theorem ways_nn (Z : Finset (Site L)) (k : ℕ) (D B : Finset (Site L)) :
    0 ≤ ways Z k D B := by
  induction k generalizing D with
  | zero => exact one_nn _
  | succ k ih => rw [ways];exact sum_nonneg fun _ _ => ih _

theorem Joint.ways_le (hj : Joint G₁ hh) (Z D : Finset (Site L)) (he : D.card+k=n) :
    G₁.lot hh (fun a => ways Z k D a.2) ≤ (Z.card:ℝ)^k * (n*cost s)^n := by
  induction k generalizing D with
  | zero =>
    rw [Nat.add_zero] at he
    rw [pow_zero,one_mul,← he];exact hj _
  | succ k ih =>
    simp only [ways,Avg.sum]
    apply (sum_le_card_nsmul _ _ ((Z.card:ℝ)^k * (n*cost s)^n)
      (fun x hx => ih (insert x D) (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2];omega))).trans
    rw [nsmul_eq_mul,pow_succ',mul_assoc]
    have ht := cost_pos G₁.time
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)

theorem ways_ge (hd : D ⊆ B) (ht : t + (D.card:ℝ) + k ≤ (Z ∩ B).card) (hp : 0 ≤ t) :
    t^k ≤ ways Z k D B := by
  induction k generalizing D with
  | zero => simp [ways,Ledger.one,hd]
  | succ k ih =>
    let Y := (Z ∩ B) \ D
    have hy : t ≤ (Y.card:ℝ) := by
      have he : ((Z ∩ B).card:ℝ) ≤ Y.card + (D.card:ℝ) := by
        unfold Y;exact_mod_cast card_le_card_sdiff_add_card
      push_cast at ht;linarith
    rw [ways,pow_succ']
    apply (mul_le_mul_of_nonneg_right hy (pow_nonneg hp k)).trans
    apply le_trans (b:=∑ _ ∈ Y, t^k)
    · simp
    apply le_trans (b:=∑ x ∈ Y, ways Z k (insert x D) B)
    · apply sum_le_sum;intro x hx
      obtain ⟨he,hn⟩ := mem_sdiff.mp hx
      apply ih (insert_subset (mem_inter.mp he).2 hd)
      rw [card_insert_of_notMem hn];push_cast at ht ⊢;linarith
    exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (inter_subset_left) (Subset.refl _))
      (fun _ _ _ => ways_nn ..)

def crowded (Z B : Finset (Site L)) (u : ℝ) := u < ((Z ∩ B).card:ℝ)

theorem Joint.crowd (hj : Joint G₁ hh) (Z : Finset (Site L))
    (ht : 0 < t) (hn : t+n ≤ K) (hc : Z.card * (n*cost s) ≤ t*exp (-1)) :
    G₁.lot hh (fun a => Ledger.one (crowded Z a.2 K)) ≤ exp (-(n:ℝ)) := by
  apply le_of_mul_le_mul_left _ (pow_pos ht n)
  rw [← Avg.scale]
  apply le_trans _ ((hj.ways_le Z ∅ (k:=n) (n:=n) (by simp)).trans ?_)
  · apply Avg.mono;intro a;rw [Ledger.one];split
    next h => rw [mul_one];apply ways_ge (empty_subset _) _ ht.le
              rw [card_empty,Nat.cast_zero,add_zero];exact hn.trans (le_of_lt h)
    rw [mul_zero];exact ways_nn ..
  have hp := cost_pos G₁.time
  rw [← mul_pow,show -(n:ℝ) = n*(-1:ℝ) by ring,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hc _

end Dyson.Census
