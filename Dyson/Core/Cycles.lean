module
public import Dyson.Core.Lift

/-! Cycles are the orbits of the full permutation, including fixed sites.
A periodic two-colour assignment is exactly one Boolean per orbit. -/

@[expose] public section
noncomputable section
open Equiv
namespace Dyson.Core

variable {α : Type}

def Cycle (a : Lift α) := Quotient (Perm.SameCycle.setoid a.perm)
instance (a : Lift α) : DecidableEq (Cycle a) := Classical.decEq _
instance [Fintype α] (a : Lift α) : Fintype (Cycle a) := by
  unfold Cycle; exact Fintype.ofFinite _

def orbit (a : Lift α) (i : α) : Cycle a := Quotient.mk _ i

theorem orbit_eq {a : Lift α} {i j : α} :
    orbit a i = orbit a j ↔ a.perm.SameCycle i j :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[simp] theorem orbit_perm (a : Lift α) (i : α) :
    orbit a (a.perm i) = orbit a i :=
  orbit_eq.mpr (Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl)

@[simp] theorem orbit_inv (a : Lift α) (i : α) :
    orbit a (a.perm.symm i) = orbit a i :=
  orbit_eq.mpr (Perm.sameCycle_symm_apply_left.mpr Perm.SameCycle.rfl)

theorem orbit_surjective (a : Lift α) : Function.Surjective (orbit a) :=
  fun c => Quotient.exists_rep c

def colour (a : Lift α) (b : Cycle a → Bool) : Spin α := fun i => b (orbit a i)

theorem colour_fixed (a : Lift α) (b : Cycle a → Bool) :
    paint a (colour a b) = colour a b := by
  funext i; simp [paint, colour]

variable [Fintype α]

abbrev Fixed (a : Lift α) := {σ : Spin α // paint a σ = σ}

theorem fixed_constant {a : Lift α} (σ : Fixed a) {i j : α}
    (h : a.perm.SameCycle i j) : σ.val i = σ.val j := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (by rw [← paint_perm a σ.val ((a.perm^n) i), σ.property])

def colourEquiv (a : Lift α) : (Cycle a → Bool) ≃ Fixed a where
  toFun b := ⟨colour a b, colour_fixed a b⟩
  invFun σ := Quotient.lift σ.val (fun _ _ h => fixed_constant σ h)
  left_inv b := by
    funext c
    obtain ⟨i,rfl⟩ := orbit_surjective a c
    rfl
  right_inv σ := by ext i; rfl

def fiber (a : Lift α) (c : Cycle a) := {i : α // orbit a i = c}
instance (a : Lift α) (c : Cycle a) : Fintype (fiber a c) := by unfold fiber; infer_instance
def point {a : Lift α} {c : Cycle a} (i : fiber a c) : α := i.val

def length (a : Lift α) (c : Cycle a) := Fintype.card (fiber a c)
def displacement (a : Lift α) (c : Cycle a) := ∑ i : fiber a c, a.disp (point i)

theorem cycle_sum {R : Type} [AddCommMonoid R] (a : Lift α) (f : α → R) :
    (∑ c : Cycle a, ∑ i : fiber a c, f (point i)) = ∑ i, f i :=
  Fintype.sum_fiberwise (orbit a) f

theorem length_pos (a : Lift α) (c : Cycle a) : 0 < length a c := by
  obtain ⟨i,h⟩ := orbit_surjective a c
  exact Fintype.card_pos_iff.mpr ⟨⟨i,h⟩⟩

theorem length_sum (a : Lift α) : ∑ c, length a c = Fintype.card α := by
  simpa [length] using cycle_sum a (fun _ => (1:ℕ))

theorem displacement_sum (a : Lift α) : ∑ c, displacement a c = ∑ i, a.disp i :=
  cycle_sum a a.disp

theorem colour_mag (a : Lift α) (b : Cycle a → Bool) :
    mag (colour a b) = (∑ c, charge (b c)*length a c)/2 := by
  unfold mag
  rw [← cycle_sum a (fun i => charge (colour a b i))]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  have h (i : fiber a c) : colour a b (point i) = b c := congrArg b i.property
  simp_rw [h]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
  rfl

theorem colour_current (a : Lift α) (b : Cycle a → Bool) :
    current a (colour a b) = ∑ c, charge (b c)*displacement a c := by
  unfold current
  rw [← cycle_sum a (fun i => charge (colour a b i)*(a.disp i : ℝ))]
  apply Finset.sum_congr rfl
  intro c _
  have h (i : fiber a c) : colour a b (point i) = b c := congrArg b i.property
  simp_rw [h, displacement, Int.cast_sum, Finset.mul_sum]

variable [DecidableEq α]

theorem fixed_card (a : Lift α) : Fintype.card (Fixed a) = 2 ^ Fintype.card (Cycle a) := by
  rw [← Fintype.card_congr (colourEquiv a), Fintype.card_fun, Fintype.card_bool]

theorem colour_sum {R : Type} [AddCommMonoid R] (a : Lift α) (f : Spin α → R) :
    (∑ σ : Spin α, if paint a σ = σ then f σ else 0) =
        ∑ b : Cycle a → Bool, f (colour a b) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun σ => paint a σ = σ)]
  have ha : (∑ σ : Fixed a, if paint a σ.val = σ.val then f σ.val else 0) =
      ∑ σ : Fixed a, f σ.val := by
    apply Finset.sum_congr rfl
    intro σ _
    exact ite_eq_left σ.property
  have hb : (∑ σ : {σ : Spin α // ¬paint a σ = σ},
      if paint a σ.val = σ.val then f σ.val else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ _
    exact ite_eq_right σ.property
  rw [ha, hb, add_zero]
  exact (Equiv.sum_comp (colourEquiv a) (fun σ => f σ.val)).symm

end Dyson.Core
