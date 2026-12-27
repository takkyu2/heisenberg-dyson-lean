module
public import Dyson.Core.Probe.Adjoint

@[expose] public section
noncomputable section
namespace Dyson.Core.Probe
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}

def Fair (S : Bet) : Prop := ∀ M a, samples ahead S M a = 0

def center (S : Bet) : Bet := fun v M a => S v M a - samples ahead S M a
theorem fair (S : Bet) : Fair (center S) := by
  intro M a
  change M.Fresh (fun y => S (ahead M a y) M a - samples ahead S M a) = 0
  rw [Avg.sub, Avg.const]
  exact sub_self _

theorem Local.center (h : Local φ S) (H : Fine s φ) : Local φ (Probe.center S) := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  exact h.sub (Local.same (h.average H) hC (fun _ a => hb.avg a))

def profit (S : Bet) : (n : ℕ) → Plan n
  | 0 => fun _ _ _ => 0
  | n+1 => fun l M a => first S n l M a + tail (profit S n) l M a

theorem Local.profit (h : Local φ S) (n : ℕ) : Local φ (Probe.profit S n) := by
  induction n with
  | zero => exact Local.cyl (constant 0)
  | succ n ih => exact (h.first n).add ih.tail

theorem read_profit (S : Bet) (w : Path M n) :
    read (profit S n) w = addUp (pay S) n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨a,y,l⟩
    change read (first S n) (begin (a,y) l) + read (tail (profit S n)) (begin (a,y) l) = _
    rw [read_first,read_tail,ih]
    rfl

theorem Fair.mean (h : Fair S) (a : Root M) :
    M.Fresh (fun y => pay S (a,y)) = 0 := h M a

theorem Fair.zero (h : Fair S) (n : ℕ) (a : Root M) : meanAt (pay S) n a = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [meanAt_succ,h.mean,P,ih,Avg.const,zero_add]

theorem Fair.hd (h : Fair S) (n : ℕ) (e : Step M) :
    pay (head (profit S (n+1))) e = pay S e := by
  rw [head_eq]
  simp only [read_profit,add_cons,Avg.add,Avg.const]
  exact add_eq_left.mpr (h.zero n _)

theorem Fair.prev (h : Fair S) (w : Path M n) :
    read (past (rem (profit S (n+1)))) w = read (profit S n) w := by
  rw [past_eq]
  simp only [read_rem,read_profit,h.hd,add_cons,add_sub_cancel_left,
    Traverse.path,toPt,arrive_back,Prod.mk.eta,Avg.const]

theorem quartic (hx : |X| ≤ C) (Y : ℝ) :
    (Y+X)^4 ≤ Y^4+4*Y^3*X+8*Y^2*C^2+3*C^4 := by
  have hb : X^2 ≤ C^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hd : X^4 ≤ C^4 := by rw [show 4=2*2 by rfl,pow_mul,pow_mul]
                            exact pow_le_pow_left₀ (sq_nonneg _) hb _
  nlinarith only [hd,mul_le_mul_of_nonneg_left hb (sq_nonneg Y),sq_nonneg (Y*X-X^2)]

theorem Fair.two (h : Fair S) (hb : Bound S C) (a : Root M) (x : ℝ) :
    M.Fresh (fun y => (x+pay S (a,y))^2) ≤ x^2+C^2 := by
  simp only [add_sq,Avg.add,Avg.const,Avg.scale,h.mean,mul_zero,add_zero]
  exact add_le_add le_rfl (M.Fresh.le fun y => sq_le_sq.mpr ((hb.pay _).trans (le_abs_self _)))

theorem Fair.four (h : Fair S) (hb : Bound S C) (a : Root M) (x : ℝ) :
    M.Fresh (fun y => (x+pay S (a,y))^4) ≤ x^4+8*x^2*C^2+3*C^4 := by
  apply le_trans (M.Fresh.mono (fun y => quartic (hb.pay (a,y)) x))
  simp only [Avg.add,Avg.const,Avg.scale,h.mean,mul_zero,add_zero,le_refl]

theorem Fair.four_sum (h : Fair S) (hb : Bound S C) (n : ℕ) (a : Root M) (x : ℝ) :
    draw M.Fresh n (fun l => (x+addUp (pay S) n (a,l))^4) ≤
      x^4+8*n*x^2*C^2+4*(n:ℝ)^2*C^4 := by
  induction n generalizing a x with
  | zero => change (x+0)^4 ≤ _;simp
  | succ n ih =>
    change M.Fresh (fun y => draw M.Fresh n fun l =>
      (x+(pay S (a,y) + addUp (pay S) n (a.arrive y,l)))^4) ≤ _
    simp only [← add_assoc]
    apply le_trans (M.Fresh.mono (fun y => ih (a.arrive y) (x+pay S (a,y))))
    rw [Avg.add,Avg.add,Avg.mul,Avg.scale,Avg.const,Nat.cast_succ]
    apply (add_le_add (add_le_add (h.four hb a x)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.two hb a x)
        (by positivity)) (sq_nonneg _))) le_rfl).trans
    linarith only [show 0 ≤ C^4 by positivity]

theorem Fair.fourth (h : Fair S) (hb : Bound S C) (n : ℕ) (M : Model) :
    Traverse.law M n (fun w => read (profit S n) w^4) ≤ 4*(n:ℝ)^2*C^4 := by
  simp only [law_eq,read_profit]
  apply M.pool.le;intro a
  simpa using h.four_sum hb n a 0

end Dyson.Core.Probe
