module
public import Dyson.Channel.Barrier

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

def cross (α : Cubic.Site →+ ℝ) (x : Site L) (r : Story L) (t : ℝ) : Prop :=
  ∃ a b, r = a++b ∧ t < α (disp a x)

theorem cross_shift (ht : 0 ≤ t) (h : cross α x (c::r) t) :
    cross α (swap c x) r (t-α (inc c x)) := by
  obtain ⟨a,b,he,hb⟩ := h
  cases a with
  | nil => simp [disp] at hb;linarith
  | cons d a =>
    rw [List.cons_append,List.cons.injEq] at he
    rw [← he.1,disp,map_add] at hb
    exact ⟨a,b,he.2,by linarith only [hb]⟩

theorem crossing (h : UnitForm α) (g : Regular μ B r K)
    (hi : i ∉ B) (hρ : Mild K ρ) (t : ℝ) :
    μ.run r.length (fun w => Ledger.one (cross α i (update B r w) t)) ≤
    exp (weight K ρ * duration μ r - ρ*t) * value μ ρ B r i := by
  induction r generalizing B i t with
  | nil =>
    have he : cross α i ([]:Story L) t → t < 0 := by
      rintro ⟨a,b,ha,hb⟩
      have hx := (List.append_eq_nil_iff.mp ha.symm).1
      simpa [hx,disp] using hb
    simp only [List.length_nil,Mesh.run_zero,Screen.update,duration_nil,mul_zero,zero_sub]
    have hv := value_ge hρ.1 μ B [] i
    rw [Ledger.one];split
    next ht => exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.1 (he ht).le))) hv
    exact mul_nonneg (exp_pos _).le (zero_le_one.trans hv)
  | cons c r ih =>
    by_cases ht : t < 0
    · apply Avg.le;intro w
      exact (one_le _).trans (one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr
        (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hρ.1 ht.le).trans
          (mul_nonneg (weight_nn g.nn _) (duration_nn ..))))) (value_ge hρ.1 ..))
    have hg := tail_regular g
    rw [List.length_cons,Mesh.front]
    apply le_trans (b:=exp (weight K ρ * duration μ r-ρ*t)*
      μ.atom (fun e => exp (ρ*α (inc (repl B c e) i)) *
        value μ ρ (send B c) r (swap (repl B c e) i)))
    · rw [← Avg.scale];apply Avg.mono;intro e
      apply le_trans _ ((ih hg (remain hi c e) (t-α (inc (repl B c e) i))).trans_eq ?_)
      · apply Avg.mono;intro w;rw [Screen.update]
        by_cases hc : cross α i (repl B c e :: update (send B c) r w) t
        · simp [Ledger.one,hc,cross_shift (not_lt.mp ht) hc]
        rw [Ledger.one,ite_eq_right hc];exact one_nn _
      rw [← mul_assoc,← exp_add];congr 2;ring
    apply (mul_le_mul_of_nonneg_left (exponential h g hi hρ) (exp_pos _).le).trans_eq
    rw [← mul_assoc,← exp_add,show duration μ (c::r)=μ.d+duration μ r by
      rw [show c::r=[c]++r from rfl,duration_join,Cuts.duration_tick]]
    congr 2;ring

theorem crosses (h : UnitForm α) (g : Regular μ B r K)
    (hi : i ∉ B) (hρ : Mild K ρ) (t : ℝ) :
    μ.run r.length (fun w => Ledger.one (cross α i (update B r w) t)) ≤
    2*exp (weight K ρ * duration μ r - ρ*t) :=
  (crossing h g hi hρ t).trans ((mul_le_mul_of_nonneg_left (hρ.small g hi)
    (exp_pos _).le).trans_eq (mul_comm ..))

end Dyson.Channel
