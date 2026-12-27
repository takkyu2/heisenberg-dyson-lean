module
public import Dyson.Core.Arc.Join
public import Dyson.Core.Sweeps.Gates

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Sweeps

theorem raw_finish (a : Lift α) (B : Finset α) :
    kernel (raw a B) * blind (forward a B) = kernel (raw a B) := by
  ext i j; rw [blind_right,raw_row]
  by_cases h : a.perm i = j
  · subst j; simp
  simp [h]

theorem route_idle : route (idle α).perm = 1 := by rw [← wire_zero,wire_idle]

def start (α : Type) [Fintype α] [DecidableEq α] : Experiment (sealPins (∅ : Finset α)) where
  path _ := idle α
  fresh B _ := raw (idle α) B
  record _ := rfl
  exposed _ _ _ _ := rfl
  exact _ _ _ := rfl
  transition B _ := by
    change _ = blind B * arrow (move (idle α).perm)
    rw [raw_kernel,arrow_move]
  finish B _ := raw_finish _ B

def fire (e : Edge L) (r : Bool) := if r then bond e else idle _

def obscure (e : Edge L) (p : ℝ) (B : Finset (Site L)) (r : Bool) :=
  if Disjoint B {e.1,tip e} then blend p (raw (idle _) B) (raw (bond e) B)
  else raw (fire e r) B

theorem kernel_blend (A D : Aug α) (p : ℝ) :
    kernel (blend p A D) = blend p (kernel A) (kernel D) := rfl

variable (hL : 3 ≤ L) (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1)
include hL in
theorem obscure_exact (B : Finset (Site L)) (f : Bool → Aug (Site L) → ℝ)
    (hf : ∀ r, Test (f r)) :
    ∑ r, chance p r * f (hide {e.1,tip e} B r) (raw (fire e r) B) =
      ∑ r, chance p r * f (hide {e.1,tip e} B r) (obscure e p B (hide {e.1,tip e} B r)) := by
  by_cases hd : Disjoint B {e.1,tip e}
  · obtain ⟨hx,hy⟩ := (disj _ _).mp hd
    simp [obscure,hide,hd,chance,fire,(hf false).blend (gate_linked hL hx hy)]; ring
  · simp [obscure,hide,hd]

theorem forward_hide (B : Finset (Site L)) (hd : Disjoint B {e.1,tip e}) :
    forward (bond e) B = forward (idle _) B := by
  apply image_congr
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (fun he => (disj _ _ |>.mp hd).1 (he ▸ hi))
    (fun he => (disj _ _ |>.mp hd).2 (he ▸ hi))

def coinGate (hL : 3 ≤ L) (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Experiment (Trial.swap e.1 (tip e) hp) where
  path := fire e
  fresh := obscure e p
  record r := by cases r <;> rfl
  exposed B r i hi := by
    change (fire e (hide _ _ r)).disp i = _
    by_cases hd : Disjoint B {e.1,tip e}
    · have hx : i ≠ e.1 := fun he => (disj _ _ |>.mp hd).1 (he ▸ hi)
      have hy : i ≠ tip e := fun he => (disj _ _ |>.mp hd).2 (he ▸ hi)
      cases r <;> simp [hide,hd,fire,bond,hx,hy,idle]
    simp [hide,hd]
  exact := obscure_exact hL e
  transition B r := by
    rw [pick_eq,obscure,pick]
    split
    · rw [kernel_blend,raw_kernel,raw_kernel,route_idle,mixSwap,blend,blend,
        Matrix.mul_add,mul_smul_comm,mul_smul_comm]; rfl
    · cases r <;> simp [fire,route_idle] <;> rfl
  finish B r := by
    have he : (Trial.swap e.1 (tip e) hp).next B r = forward (fire e r) B := by
      cases r <;> rfl
    rw [he,obscure]
    split
    · rename_i hd
      have h₁ := raw_finish (bond e) B
      rw [forward_hide e B hd] at h₁
      rw [kernel_blend]
      cases r <;> simp only [fire,ite_true,ite_false,Bool.false_eq_true,forward_hide e B hd,
        blend,Matrix.add_mul,smul_mul_assoc,h₁,raw_finish]
    exact raw_finish _ _

end Dyson.Core.Arc
