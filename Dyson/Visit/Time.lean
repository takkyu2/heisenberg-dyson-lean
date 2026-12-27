module
public import Dyson.Visit.Period

@[expose] public section
noncomputable section
namespace Dyson.Visit
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃ green step)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry (Near Point)
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {v p q u : Cubic.Site} {f g : Cubic.Site → ℝ}
variable {A T : Finset Cubic.Site}

theorem swap_seen (hx : x ∈ B) (c : Tick L) : swap (seen B c) x = swap c x := by
  simpa [record,dest] using recorded [c] hx

def contact (μ : Mesh L) (R : ℕ) : Site L → Site L → Story L → ℝ
  | _,_,[] => 0
  | x,y,c::r => μ.d*one (Near x y R) + contact μ R (swap c x) (swap c y) r

theorem contact_record (μ : Mesh L) (R : ℕ) (hx : x ∈ B) (hy : y ∈ B) (r : Story L) :
    contact μ R x y (record B r) = contact μ R x y r := by
  induction r generalizing x y B with
  | nil => rfl
  | cons c r ih =>
    rw [record,contact,swap_seen hx,swap_seen hy,ih (mem_send.mpr hx) (mem_send.mpr hy),contact]

theorem contact_join (μ : Mesh L) (R : ℕ) (x y : Site L) (r w : Story L) :
    contact μ R x y (r++w) = contact μ R x y r + contact μ R (dest r x) (dest r y) w := by
  induction r generalizing x y with
  | nil => simp [contact,dest]
  | cons c r ih =>
    simp only [List.cons_append,contact,dest,Equiv.Perm.mul_apply,ih,add_assoc]

variable {U : Site L → ℝ}

theorem Barrier.mgf (hu : Barrier L R C ε U) (he : 0 < ε) (hc : 0 < C)
    (μ : Mesh L) (hne : x ≠ y) :
    exp (μ.d*one (Near x y R) / C) * μ.atom (fun c => U (swap c x-swap c y)) ≤
    exp (μ.d*ε)*U (x-y) := by
  rw [← le_div_iff₀' (exp_pos _),mul_div_right_comm,← exp_sub]
  apply (hu.loss μ x y hne).trans
  obtain ⟨hl,hh⟩ := hu.small (x-y)
  have hx : 0 ≤ U (x-y) := zero_le_one.trans hl
  have hy := mul_le_mul_of_nonneg_right hl (mul_nonneg μ.nn he.le)
  have ht := mul_le_mul_of_nonneg_left hh (div_nonneg (mul_nonneg μ.nn (one_nn (Near x y R))) hc.le)
  rw [div_mul_cancel₀ _ hc.ne'] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx)
  linarith only [hy,ht]

theorem Barrier.run (hu : Barrier L R C ε U) (he : 0 < ε) (hc : 0 < C)
    (μ : Mesh L) (hne : x ≠ y) (n : ℕ) :
    μ.run n (fun r => exp (contact μ R x y r / C)) ≤ exp (n*μ.d*ε)*U (x-y) := by
  induction n generalizing x y with
  | zero => simpa [contact] using (hu.small (x-y)).1
  | succ n ih =>
    rw [μ.front]
    simp only [contact,add_div,exp_add,(μ.run n).scale]
    apply le_trans (b:=μ.atom (fun c => exp (n*μ.d*ε) *
      (exp (μ.d*one (Near x y R)/C) * U (swap c x - swap c y))))
    · apply Avg.mono;intro c; rw [mul_left_comm (exp (n*μ.d*ε))]
      exact mul_le_mul_of_nonneg_left (ih ((swap c).injective.ne hne)) (exp_pos _).le
    rw [Avg.scale,Avg.scale,Nat.cast_succ,add_mul,one_mul,add_mul,exp_add,mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_left (hu.mgf he hc μ hne) (exp_pos _).le

theorem exp_tail {α : Type} (P : Avg α) (F : α → ℝ) (t : ℝ) :
    P (fun a => one (t < F a)) ≤ exp (-t)*P (fun a => exp (F a)) := by
  rw [← Avg.scale]
  apply Avg.mono;intro a;rw [← exp_add,one];split
  next h => exact one_le_exp_iff.mpr (by linarith)
  exact (exp_pos _).le

theorem Barrier.tail (hu : Barrier L R C (1/s) U) (hc : 0 < C) (hs : 0 < s)
    (g : Grid L s) (hne : x ≠ y) (t : ℝ) :
    g.p.run (g.n+g.n) (fun r => one (t < contact g.p R x y r)) ≤
      exp (-(t/C)) * (exp 1*C) := by
  have hh := hu.run (by positivity) hc g.p hne (g.n+g.n)
  rw [g.length,mul_one_div,div_self hs.ne'] at hh
  have ht := exp_tail (g.p.run (g.n+g.n)) (fun r => contact g.p R x y r / C) (t/C)
  simp only [div_lt_div_iff_of_pos_right hc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (hu.small _).2 (exp_pos _).le)) (exp_pos _).le)

theorem tilted {g : Grid L s} (ht : Tracks.Dominates g h ε) (B : Finset (Site L))
    (hb : B.card ≤ 2) (E : Story L → Prop)
    (he : ∀ r, E (record B r) ↔ E r) :
    paintLaw g.p (g.n+g.n) h (fun r => one (E r)) ≤
      Tracks.fee * g.p.run (g.n+g.n) (fun r => one (E r)) + ε :=
  ht B hb _ (fun _ _ => ⟨one_nn _,one_le _⟩) (fun r _ => congrArg one (propext (he r)))

theorem tilted_tail {g : Grid L s} (hu : Barrier L R C (1/s) U)
    (hc : 0 < C) (hs : 0 < s) (ht : Tracks.Dominates g h ε) (hne : x ≠ y) (t : ℝ) :
    paintLaw g.p (g.n+g.n) h (fun r => one (t < contact g.p R x y r)) ≤
      Tracks.fee * (exp (-(t/C)) * (exp 1*C)) + ε := by
  apply le_trans (tilted ht {x,y} (by simp [hne]) _ _)
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (hu.tail hc hs g hne t)
      Tracks.fee_pos.le) _
  intro r
  rw [contact_record g.p R (B:={x,y}) (by simp : x ∈ ({x,y} : Finset _)) (by simp : y ∈ ({x,y} : Finset _))]

end Dyson.Visit
