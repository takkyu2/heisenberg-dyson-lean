module
public import Dyson.Core.Cycles

/-! A lifted path agrees with the endpoint coordinate modulo L.
The displacement summed around *each* permutation cycle is divisible by L. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

variable {α E : Type} {L : ℕ}

def Compatible (x : α → ZMod L) (a : Lift α) : Prop :=
  ∀ i, x (a.perm i) = x i + (a.disp i : ZMod L)

theorem compatible_word (x : α → ZMod L) (bond : E → Lift α)
    (h : ∀ e, Compatible x (bond e)) (n : ℕ) (w : Fin n → E) :
    Compatible x (word bond n w) := by
  induction n with
  | zero => intro i; simp [word, idle]
  | succ n ih =>
    intro i
    rw [word]
    unfold Compatible at h ih
    simp only [follow, Equiv.trans_apply, ih, h, Int.cast_add, add_assoc]

def next (a : Lift α) (c : Cycle a) : Equiv.Perm (fiber a c) :=
  a.perm.subtypePerm (p := fun i => orbit a i = c) (fun i => by simp)

variable [Fintype α]

theorem compatible_dvd {x : α → ZMod L} {a : Lift α} (h : Compatible x a) (c : Cycle a) :
    (L : ℤ) ∣ displacement a c := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, displacement, Int.cast_sum]
  have he : (∑ i : fiber a c, x (a.perm (point i))) = ∑ i : fiber a c, x (point i) :=
    Equiv.sum_comp (next a c) (fun i => x (point i))
  unfold Compatible at h
  simp_rw [h, Finset.sum_add_distrib] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

def winding (L : ℕ) (a : Lift α) (c : Cycle a) := displacement a c / (L : ℤ)

theorem mul_winding {x : α → ZMod L} {a : Lift α} (h : Compatible x a) (c : Cycle a) :
    (L : ℤ) * winding L a c = displacement a c :=
  Int.mul_ediv_cancel' (compatible_dvd h c)

theorem winding_sum [NeZero L] {x : α → ZMod L} {a : Lift α}
    (h : Compatible x a) (hz : ∑ i, a.disp i = 0) : ∑ c, winding L a c = 0 := by
  apply mul_left_cancel₀ (show (L:ℤ) ≠ 0 by exact_mod_cast NeZero.ne L)
  rw [Finset.mul_sum, mul_zero, ← hz, ← displacement_sum]
  exact Finset.sum_congr rfl (fun c _ => mul_winding h c)

def spinWind (L : ℕ) (a : Lift α) (b : Cycle a → Bool) :=
  ∑ c, charge (b c) * winding L a c

theorem current_winding {x : α → ZMod L} {a : Lift α} (h : Compatible x a)
    (b : Cycle a → Bool) : current a (colour a b) = L * spinWind L a b := by
  rw [colour_current, spinWind, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← mul_winding h c]
  push_cast
  ring

end Dyson.Core
