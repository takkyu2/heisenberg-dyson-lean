module
public import Dyson.Channel.Crossing

@[expose] public section
noncomputable section
namespace Dyson.Channel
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
open Dyson.Cuts (Regular cuts slope tally jumps)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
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

def coord (k : Fin 3) : Cubic.Site →+ ℝ where
  toFun p := (ptr p k : ℝ)
  map_zero' := by fin_cases k <;> simp [ptr]
  map_add' a b := by fin_cases k <;> simp [ptr]

theorem coord_unit (k : Fin 3) : UnitForm (coord k) := by
  intro v hv
  change |(ptr v k : ℝ)| ≤ 1
  simp only [Cubic.dirs,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases k <;>
    norm_num [ptr,e₁,e₂,e₃]

theorem UnitForm.neg (h : UnitForm α) : UnitForm (-α) := by
  intro v hv;simpa using h v hv

def stays (x : Site L) (r : Story L) (R : ℕ) : Prop :=
  ∀ a b, r = a++b → near 0 (ptr (disp a x)) R

theorem stays.at_end (h : stays x r R) (hl : 3 ≤ L) : Near x (dest r x) R :=
  near_iff.mpr ⟨_,h r [] (by simp),landing hl r x⟩

theorem stays.head (h : stays x (r++w) R) : stays x r R := by
  intro a b he;exact h a (b++w) (by rw [he,List.append_assoc])

theorem stays.all (h : stays x r R) (hl : 3 ≤ L) (he : r = u++v) :
    Near x (dest u x) R := by rw [he] at h;exact h.head.at_end hl

theorem far (h : ¬ stays x r R) :
    ∃ k : Fin 3, cross (coord k) x r R ∨ cross (-(coord k)) x r R := by
  unfold stays near at h;push Not at h
  obtain ⟨a,b,he,k,hk⟩ := h
  simp only [Pi.zero_apply,zero_add] at hk
  by_cases hh : ptr (disp a x) k ≤ R
  · refine ⟨k, Or.inr ⟨a,b,he,?_⟩⟩
    have hz : (R:ℤ) < -ptr (disp a x) k := by omega
    change (R:ℝ) < -(ptr (disp a x) k:ℝ)
    exact_mod_cast hz
  exact ⟨k,Or.inl ⟨a,b,he,by change (R:ℝ) < (ptr (disp a x) k:ℝ);exact_mod_cast lt_of_not_ge hh⟩⟩

theorem far_bound (g : Regular μ B r K) (hi : i ∉ B) (hρ : Mild K ρ) (R : ℕ) :
    μ.run r.length (fun w => Ledger.one (¬ stays i (update B r w) R)) ≤
    12*exp (weight K ρ * duration μ r - ρ*R) := by
  let E := fun (k : Fin 3) w => Ledger.one (cross (coord k) i (update B r w) R) +
    Ledger.one (cross (-(coord k)) i (update B r w) R)
  have he (w : Story L) (k : Fin 3) : 0 ≤ E k w := add_nonneg (one_nn _) (one_nn _)
  have ht (w : Story L) : Ledger.one (¬stays i (update B r w) R) ≤ ∑ k, E k w := by
    rw [Ledger.one];split
    next h =>
      obtain ⟨k,hk⟩ := far h
      apply le_trans _ (single_le_sum (f:=fun k => E k w) (fun j _ => he w j) (mem_univ k))
      unfold E
      rcases hk with h|h
      · rw [Ledger.one,ite_eq_left h];exact le_add_of_nonneg_right (one_nn _)
      exact le_add_of_nonneg_of_le (one_nn _) (by simp [Ledger.one,h])
    exact sum_nonneg fun k _ => he w k
  apply ((μ.run r.length).mono ht).trans
  rw [Avg.sum]
  let b := exp (weight K ρ * duration μ r - ρ*R)
  apply le_trans (b:=∑ _ : Fin 3, (2*b+2*b))
  · apply sum_le_sum;intro k _
    unfold E;rw [Avg.add]
    exact add_le_add (crosses (coord_unit k) g hi hρ R) (crosses (coord_unit k).neg g hi hρ R)
  simp [b];linarith

end Dyson.Channel
