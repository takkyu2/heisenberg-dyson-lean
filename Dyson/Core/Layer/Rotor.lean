module
public import Dyson.Core.Switches.Concentrate

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical Fin.CommRing

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n : ℕ} [NeZero n]

def rotor (g : Fin n → Equiv.Perm α) : Equiv.Perm (Fin n × α) where
  toFun u := (u.1+1,g u.1 u.2)
  invFun u := (u.1-1,(g (u.1-1)).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

def partialRun (g : Fin n → Equiv.Perm α) : ℕ → Equiv.Perm α
  | 0 => 1
  | k+1 => if h : k<n then g ⟨k,h⟩ * partialRun g k else 1

variable (g : Fin n → Equiv.Perm α)

def through (k : ℕ) (x : α) : Fin n × α := (k,partialRun g k x)

theorem through_succ (k : ℕ) (hk : k<n) (x : α) :
    rotor g (through g k x) = through g (k+1) x := by
  have he : (k:Fin n) = ⟨k,hk⟩ := Fin.ext (by simp [Fin.val_natCast,Nat.mod_eq_of_lt hk])
  change ((k:Fin n)+1,g k (partialRun g k x)) = _
  simp [through,partialRun,hk,he]

theorem fixed_iff (σ : Equiv.Perm α) (U : Finset α) :
    U.image σ = U ↔ ∀ x, σ x ∈ U ↔ x ∈ U := by
  constructor
  · intro h x
    conv => lhs;rw [← h]
    rw [in_image,Equiv.symm_apply_apply]
  intro h
  ext x
  rw [in_image,← h (σ.symm x),Equiv.apply_symm_apply]

def unwind : Equiv.Perm (Fin n × α) where
  toFun u := (u.1,partialRun g u.1 u.2)
  invFun u := (u.1,(partialRun g u.1).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

def liftSet (U : Finset α) := (univ ×ˢ U).image (unwind g)

@[simp] theorem lift_mem (U : Finset α) (t : Fin n) (x : α) :
    (t,x) ∈ liftSet g U ↔ (partialRun g t).symm x ∈ U := by
  rw [liftSet,in_image];simp [unwind]

@[simp] theorem lift_initial (U : Finset α) (x : α) :
    ((0:Fin n),x) ∈ liftSet g U ↔ x ∈ U := by rw [lift_mem];rfl

theorem through_mem (U : Finset α) (k : ℕ) (hk : k ≤ n)
    (h : U.image (partialRun g n) = U) (x : α) :
    through g k x ∈ liftSet g U ↔ x ∈ U := by
  rcases hk.eq_or_lt with he|he
  · subst k
    have h0 : (n:Fin n) = 0 := by ext;simp
    rw [through,h0,lift_initial]
    exact (fixed_iff _ _).mp h x
  simp [through,Fin.val_natCast,Nat.mod_eq_of_lt he]

theorem lift_fixed (U : Finset α) (h : U.image (partialRun g n) = U) :
    (liftSet g U).image (rotor g) = liftSet g U := by
  rw [fixed_iff]
  rintro ⟨t,x⟩
  have he : (t,x) = through g t ((partialRun g t).symm x) := by simp [through]
  rw [he,through_succ g _ t.isLt,through_mem g U _ t.isLt h,through_mem g U _ t.isLt.le h]

theorem project_fixed (V : Finset (Fin n × α)) (h : V.image (rotor g) = V) :
    ∃ U, Finset.image (partialRun g n) U = U ∧ liftSet g U = V := by
  let U := univ.filter fun x => ((0:Fin n),x) ∈ V
  have he k (hk : k ≤ n) (x : α) : through g k x ∈ V ↔ x ∈ U := by
    induction k with
    | zero => simp [U,through,partialRun]
    | succ k ih =>
      rw [← through_succ g _ hk, (fixed_iff _ _).mp h, ih (by omega)]
  refine ⟨U,(fixed_iff _ _).mpr fun x => ?_,?_⟩
  · have h0 : (n:Fin n) = 0 := by ext;simp
    simpa only [through,h0,U,mem_filter,mem_univ,true_and] using he n le_rfl x
  ext ⟨t,x⟩
  rw [lift_mem,← he t t.isLt.le]
  simp [through]

theorem rotor_Z (z : ℝ) :
    Z (fun _ => z) (rotor g) = Z (fun _ => z^n) (partialRun g n) := by
  unfold Z
  rw [← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun U _ => liftSet g U) (fun U hu => mem_filter.mpr
    ⟨mem_univ _,lift_fixed g U (mem_filter.mp hu).2⟩) ?_ ?_ ?_
  · intro a ha b hb h
    ext x
    rw [← lift_initial g a x,← lift_initial g b x,h]
  · intro V hV
    obtain ⟨U,hu,he⟩ := project_fixed g V (mem_filter.mp hV).2
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩,he⟩
  intro U _
  simp [pay,liftSet,card_image_of_injective _ (unwind g).injective,pow_mul]

end Dyson.Core.Layer
