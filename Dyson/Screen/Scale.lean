module
public import Dyson.Screen.Count

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

variable {T : α → ℝ}

theorem Modest.hitsRaw {u : α → Story L} (hu : Modest T (fun a => hits (u a)))
    (S : α → Finset (Site L)) (i j : Ext (Site L)) :
    Modest T (fun a => raw (roll (u a)) (S a) i j) := by
  have hd (x : α → Site L) : Modest T (fun a => step (roll (u a)) (S a) (x a)) := by
    apply hu.mono
    intro a
    rw [step,abs_of_nonneg (hits_nn _)]
    split
    · rw [abs_zero];exact hits_nn _
    exact hit_bound _ _
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change Modest T (fun a => kernel (raw (roll (u a)) (S a)) i j)
      apply of_bound (c:=1)
      intro a;rw [raw_row];split_ifs <;> norm_num
    | inr j => exact hd (fun _ => i)
  | inr i =>
    cases j with
    | inl j => exact hd (fun a => (dest (u a)).symm j)
    | inr j =>
      change Modest T (fun a => work (raw (roll (u a)) (S a)))
      simp only [raw_work,div_eq_mul_inv,sq]
      exact (sum _ _ (fun x => (hd (fun _ => x)).mul (hd (fun _ => x)))).mul (const _)

theorem Modest.up {u : α → ℝ} {f : α → ℝ} (h : Modest u f)
    (hc : ∀ a, |u a| ≤ |T a|) : Modest T f := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,fun a => (he a).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_right (hc a) _) hk))⟩

theorem Modest.sheetAt {p : α → Mesh L} {u : α → Story L}
    (hu : ∀ a, effort (p a) (u a) ≤ |T a|)
    (S : α → Finset (Site L)) (i j : Ext (Site L)) :
    Modest T (fun a => sheet (p a) (S a) (u a) i j) := by
  obtain ⟨k,hk,h⟩ := Modest.hitsRaw (T:=fun a : Story L × Finset (Site L) => hits a.1)
    (u:=Prod.fst) Modest.id Prod.snd i j
  have hp : 0 ≤ tariff L k := by unfold tariff; positivity
  refine ⟨k+tariff L k,by positivity,fun a => ?_⟩
  simp only [sheet,Matrix.of_apply]
  apply le_trans (Avg.abs_le ..)
  apply le_trans (b:=exp (k*(1+hits (u a))) * (p a).run (u a).length (fun r => exp (k*hits r)))
  · rw [← Avg.scale]
    apply Avg.mono
    intro w
    rw [← exp_add,← mul_add,add_assoc]
    have hh := h (update (S a) (u a) w,S a)
    simp only [abs_of_nonneg (hits_nn _)] at hh
    exact hh.trans (exp_le_exp.mpr (by gcongr;apply hits_update))
  refine (mul_le_mul_of_nonneg_left (run_exp ..) (exp_pos _).le).trans ?_
  rw [← exp_add,add_mul k (tariff L k)]
  apply exp_le_exp.mpr
  have h₁ := hu a
  unfold effort at h₁
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (u a).length) (p a).nn
  exact add_le_add (by gcongr;linarith) (by gcongr;linarith [hits_nn (u a)])

theorem hit_raw {p : α → Mesh L} {u : α → Story L}
    (hu : ∀ a, effort (p a) (u a) ≤ |T a|)
    (S : α → Finset (Site L)) (i j : Ext (Site L)) :
    Modest T (fun a => raw (roll (u a)) (S a) i j) := by
  apply Modest.hitsRaw _ S i j
  apply Modest.id.mono
  intro a
  rw [abs_of_nonneg (hits_nn _)]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (p a).nn)) (hu a)

end Dyson.Screen
