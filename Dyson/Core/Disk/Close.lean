module
public import Dyson.Core.Tensor

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix Complex
open scoped Classical

open Function
variable {α : Type} [Fintype α] [DecidableEq α] {a b c : ℂ}

theorem quadratic (h : ∀ t : ℂ, ‖t‖ ≤ 1 → a + b*t + c*t^2 ≠ 0) : a+c ≠ 0 := by
  have ha : a ≠ 0 := by simpa using h 0 (by simp)
  intro hc
  have he : c = -a := by linear_combination hc
  subst c
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 + 4*a^2) (n := 2) (by decide)
  let u := (b+d)/(2*a)
  let v := (b-d)/(2*a)
  have hu : a + b*u + -a*u^2 = 0 := by
    unfold u; field_simp; linear_combination -hd
  have hv : a + b*v + -a*v^2 = 0 := by
    unfold v; field_simp; linear_combination -hd
  have huv : u*v = -1 := by
    unfold u v; field_simp; linear_combination -hd
  have ht : 1 < ‖u‖*‖v‖ := one_lt_mul_of_lt_of_le
    (lt_of_not_ge (fun hn => h _ hn hu)) (le_of_not_gt fun hn => h _ hn.le hv)
  simp [← norm_mul,huv] at ht

def vec (t : ℂ) (a : Bool) := if a then 1 else t
def cap (t : ℂ) : Two := of fun a b => vec t a * vec t b

def slot (M : α → Two) (i : α) : Two →ₗ[ℂ] Op α where
  toFun A := tensor (update M i A)
  map_add' A B := by
    ext σ τ
    let R := ∏ j ∈ univ.erase i, M j (σ j) (τ j)
    have he (T : Two) : tensor (update M i T) σ τ = R * T (σ i) (τ i) := by
      rw [tensor,of_apply,← prod_erase_mul _ _ (mem_univ i),update_self]
      exact congrArg (· * T (σ i) (τ i)) (prod_congr rfl fun j hj => by
        rw [update_of_ne (mem_erase.mp hj).1])
    rw [Matrix.add_apply,he,he,he,Matrix.add_apply,mul_add]
  map_smul' z A := by
    ext σ τ
    let R := ∏ j ∈ univ.erase i, M j (σ j) (τ j)
    have he (T : Two) : tensor (update M i T) σ τ = R * T (σ i) (τ i) := by
      rw [tensor,of_apply,← prod_erase_mul _ _ (mem_univ i),update_self]
      exact congrArg (· * T (σ i) (τ i)) (prod_congr rfl fun j hj => by
        rw [update_of_ne (mem_erase.mp hj).1])
    simp only [RingHom.id_apply,Matrix.smul_apply,he,smul_eq_mul,mul_left_comm]

theorem close_one (F : Two →ₗ[ℂ] ℂ) (h : ∀ t, ‖t‖ ≤ 1 → F (cap t) ≠ 0) :
    F 1 ≠ 0 := by
  let A := cap 0
  let B := pauliX
  let C := (1:Two) - A
  have he (t : ℂ) : cap t = A + t • B + t^2 • C := by
    ext i j; cases i <;> cases j <;> simp [A,B,C,cap,vec,pauliX]; ring
  have hs : F A + F C ≠ 0 := by
    refine quadratic (b := F B) fun t ht => ?_
    have hm := h t ht
    rw [he,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_comm t,mul_comm (t^2)] at hm
    exact hm
  rwa [← map_add,show A + C = 1 from add_sub_cancel _ _] at hs

def lids (B : Finset α) (x : α → ℂ) (i : α) : Two :=
  if i ∈ B then 1 else cap (x i)

theorem close_all (F : Op α →ₗ[ℂ] ℂ)
    (h : ∀ x : α → ℂ, (∀ i, ‖x i‖ ≤ 1) → F (tensor fun i => cap (x i)) ≠ 0) : F 1 ≠ 0 := by
  have hh (B : Finset α) (x : α → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
      F (tensor (lids B x)) ≠ 0 := by
    induction B using Finset.induction_on generalizing x with
    | empty => rw [show lids ∅ x = fun i => cap (x i) by funext; simp [lids]]; exact h x hx
    | @insert i B hi ih =>
      have he : lids (insert i B) x = update (lids B x) i 1 := by
        funext j; by_cases hj : j = i <;> simp [lids,hj]
      rw [he]
      refine close_one (F.comp (slot (lids B x) i)) fun t ht => ?_
      have ht' : lids B (update x i t) = update (lids B x) i (cap t) := by
        funext j; by_cases hj : j = i <;> simp [lids,hj,hi]
      change F (tensor (update (lids B x) i (cap t))) ≠ 0
      rw [← ht']
      exact ih _ (fun j => by by_cases hj : j = i <;> simp [hj,ht,hx])
  have hu := hh univ (fun _ => 0) (by simp)
  rw [show lids (univ : Finset α) (fun _ => 0) = fun _ => 1 by funext; simp [lids],tensor_one] at hu
  exact hu

end Dyson.Core.Disk
