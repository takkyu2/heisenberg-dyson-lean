module
public import Dyson.Collision.Delay

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

abbrev Test := Site → Site → ℝ
variable {F G : Test}

def evolve (d : ℝ) (F : Test) (a b : Site) := F a b + d*twoTag F a b
def play (d : ℝ) (n : ℕ) (F : Test) : Test := (evolve d)^[n] F

theorem next (d : ℝ) (n : ℕ) (F : Test) :
    play d (n+1) F = play d n (evolve d F) := iterate_succ_apply _ _ _
theorem nfold (d : ℝ) (n : ℕ) (F : Test) :
    play d (n+1) F = evolve d (play d n F) := iterate_succ_apply' _ _ _

theorem evolve_add (d : ℝ) (F G : Test) :
    evolve d (fun a b => F a b + G a b) = fun a b => evolve d F a b + evolve d G a b := by
  funext a b
  unfold evolve twoTag
  rw [add_add_add_comm (F a b) (d*_) (G a b),← mul_add,← sum_add_distrib]
  congr 2
  apply sum_congr rfl;intro v _;split <;> ring

theorem evolve_scale (d c : ℝ) (F : Test) :
    evolve d (fun a b => c*F a b) = fun a b => c*evolve d F a b := by
  funext a b;unfold evolve twoTag
  rw [mul_add c,mul_left_comm c d,Finset.mul_sum _ _ c]
  congr 2
  apply sum_congr rfl;intro v _;split <;> ring

theorem play_const (d c : ℝ) (n : ℕ) :
    play d n (fun _ _ => c) = fun _ _ => c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nfold,ih];funext a b
    simp [evolve,twoTag,show ∀ x : ℝ, x+x-2*x=0 by intro;ring]

theorem play_add (d : ℝ) (n : ℕ) (F G : Test) :
    play d n (fun a b => F a b + G a b) = fun a b => play d n F a b + play d n G a b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nfold,nfold _ _ F,nfold _ _ G,ih,evolve_add]

theorem play_scale (d c : ℝ) (n : ℕ) (F : Test) :
    play d n (fun a b => c*F a b) = fun a b => c*play d n F a b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nfold,nfold _ _ F,ih,evolve_scale]

theorem play_sub (d : ℝ) (n : ℕ) (F G : Test) :
    play d n (fun a b => F a b - G a b) = fun a b => play d n F a b - play d n G a b := by
  rw [show (fun a b => F a b-G a b) = (fun a b => F a b+(-1)*G a b)
    by funext;ring,play_add,play_scale]
  funext;ring

theorem evolve_mono (hd : 0 ≤ d) (hs : 24*d ≤ 1) (hab : a ≠ b)
    (h : ∀ a b, a ≠ b → F a b ≤ G a b) : evolve d F a b ≤ evolve d G a b := by
  have he : twoTag F a b + 12*F a b ≤ twoTag G a b + 12*G a b := by
    have hc (x : ℝ) : 12*x = ∑ _v ∈ dirs, 2*x := by
      rw [sum_const,nsmul_eq_mul,dirs_card];push_cast;ring
    rw [twoTag,twoTag,hc,hc (G a b),← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum;intro v _
    split
    · linarith only [h a b hab,h b a hab.symm]
    next hn =>
      have hh : a ≠ b-v := fun h' => hn (eq_sub_iff_add_eq.mp h')
      linarith only [h _ _ hn,h _ _ hh]
  unfold evolve
  nlinarith only [mul_le_mul_of_nonneg_left he hd,
    mul_le_mul_of_nonneg_left (h a b hab) (by linarith : 0 ≤ 1-12*d)]

theorem play_mono (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) (hab : a ≠ b)
    (h : ∀ a b, a ≠ b → F a b ≤ G a b) : play d n F a b ≤ play d n G a b := by
  induction n generalizing a b with
  | zero => exact h _ _ hab
  | succ n ih => rw [nfold,nfold];exact evolve_mono hd hs hab (fun _ _ => ih)

theorem relative (d : ℝ) (n : ℕ) (f : Site → ℝ) (hab : a ≠ b) :
    play d n (fun x y => f (x-y)) a b = (slow d)^[n] f (a-b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have hm : ∀ i j, i ≠ j → play d n (fun x y => f (x-y)) i j =
        (slow d)^[n] f (i-j) := fun _ _ => ih
    have ht := tagStep_congr hm hab
    rw [tagStep,tagStep,hm a b hab] at ht
    rw [nfold,evolve,hm a b hab,iterate_succ_apply',slow]
    rw [twoTag_relative a b hab] at ht
    linear_combination (12*d)*ht

end Dyson.Collision
