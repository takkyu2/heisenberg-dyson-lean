module
public import Dyson.Core.Shelter.Time

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

def send (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ) :
    Finset (Site L) → Strip L → Site L → ℝ
  | _, [] => F
  | B, g::l => atGate G t p B g (send G t p F (advance B g) l)

def spent (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ) :
    Finset (Site L) → Strip L → ℝ
  | _, [] => 0
  | B, g::l =>
    strain G t p B g (send G t p F (advance B g) l) + spent G t p F (advance B g) l

def ledger (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ) :
    Finset (Site L) → Strip L → Site L → ℝ
  | _, [], _ => 0
  | B, g::l, x =>
    ends g.1 x*strain G t p B g (send G t p F (advance B g) l) +
      ledger G t p F (advance B g) l (shove B g x)

theorem ledger_pos (hp : 0 ≤ p) : 0 ≤ ledger G t p F B l x := by
  induction l generalizing B x with
  | nil => exact le_rfl
  | cons g l ih => rw [ledger];exact add_nonneg (mul_nonneg (ends_pos _ _) (strain_pos hp)) ih

theorem spent_pos (hp : 0 ≤ p) : 0 ≤ spent G t p F B l := by
  induction l generalizing B with
  | nil => exact le_rfl
  | cons g l ih => rw [spent];exact add_nonneg (strain_pos hp) ih

theorem ledger_sum (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ)
    (B : Finset (Site L)) (l : Strip L) :
    ∑ x, ledger G t p F B l x = 2*spent G t p F B l := by
  induction l generalizing B with
  | nil => simp [ledger,spent]
  | cons g l ih =>
    simp only [ledger,sum_add_distrib,← Finset.sum_mul,Equiv.sum_comp,ih,spent]
    rw [show (∑ x, ends g.1 x) = 2 by simp [ends_eq,sum_add_distrib];norm_num]
    ring

theorem send_join (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ) (B : Finset (Site L))
    (l u : Strip L) :
    send G t p F B (l++u) = send G t p (send G t p F (stopAt B l) u) B l := by
  induction l generalizing B with
  | nil => rfl
  | cons g l ih => rw [List.cons_append,send,ih,send]; rfl

theorem ledger_join (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ)
    (B : Finset (Site L)) (l u : Strip L) (x : Site L) :
    ledger G t p F B (l++u) x = ledger G t p (send G t p F (stopAt B l) u) B l x +
      ledger G t p F (stopAt B l) u (drag B l x) := by
  induction l generalizing B x with
  | nil => simp [ledger,drag,stopAt]
  | cons g l ih =>
    rw [List.cons_append,ledger,ih,ledger,send_join,← add_assoc]
    rfl

theorem Vanish.send (hL : 3 ≤ L) (h : Vanish (stopAt B l) F) :
    Vanish B (Shelter.send G t p F B l) := by
  induction l generalizing B with
  | nil => exact h
  | cons g l ih => exact Vanish.back hL (ih (B:=advance B g) h)

def lapse (p : ℝ) (B : Finset (Site L)) (l : Strip L) (x : Site L) :=
  p*toll B l x + jumps B l x

theorem lapse_pos (hp : 0 ≤ p) : 0 ≤ lapse p B l x :=
  add_nonneg (mul_nonneg hp (toll_pos _ _ _)) (Nat.cast_nonneg _)

theorem lapse_cons (p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool) (l : Strip L)
    (x : Site L) :
    lapse p B (g::l) x = duration p B g x+lapse p (advance B g) l (shove B g x) := by
  simp only [lapse,duration,toll,jumps,Nat.cast_add]
  split <;> push_cast <;> ring

theorem combine_time {a b u v z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z^2 ≤ a*u) (hw : w^2 ≤ b*v) :
    (z+w)^2 ≤ (a+b)*(u+v) := by
  have he := mul_le_mul hz hw (sq_nonneg _) (mul_nonneg ha hu)
  have hf : (2*z*w)^2 ≤ (a*v+b*u)^2 := by linarith [sq_nonneg (a*v-b*u)]
  linarith [le_of_sq_le_sq hf (by positivity)]

theorem time_trace (hL : 3 ≤ L) (hp : 0 ≤ p)
    (hh : ∀ e, |t*delta G e| ≤ 1/2) (F : Site L → ℝ) (B : Finset (Site L))
    (l : Strip L) (x : Site L) :
    (send G t p F B l x - F (drag B l x))^2 ≤ lapse p B l x*(8*ledger G t p F B l x) := by
  induction l generalizing x B with
  | nil => simp [send,drag,ledger]
  | cons g l ih =>
    rw [send,drag,Equiv.Perm.mul_apply,ledger,lapse_cons,mul_add (8:ℝ),← mul_assoc (8:ℝ),
      ← sub_add_sub_cancel _ (send G t p F (advance B g) l (shove B g x))]
    exact combine_time (duration_pos hp) (lapse_pos hp)
      (mul_nonneg (mul_nonneg (by norm_num) (ends_pos _ _)) (strain_pos hp))
      (mul_nonneg (by norm_num) (ledger_pos hp)) (time_gate hL hp (hh _) _ _ _) (ih _ _)

end Dyson.Core.Shelter
