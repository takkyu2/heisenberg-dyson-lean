module
public import Dyson.Core.Sectors
public import Dyson.Core.FreeEnergy.Trial

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

theorem two_site {x y : α} (h : x ≠ y) (U V : Two) (σ τ : Spin α) :
    (place x U * place y V) σ τ = U (σ x) (τ x) * V (σ y) (τ y) *
      if ∀ i, i ≠ y ∧ i ≠ x → σ i = τ i then 1 else 0 := by
  change (Quantum.single x U * Quantum.single y V) σ τ = _
  rw [Quantum.single,Quantum.single,many_mul,many,Matrix.of_apply,← mul_prod_erase univ _ (mem_univ x),
    ← mul_prod_erase _ _ (show y ∈ univ.erase x from mem_erase.mpr ⟨h.symm,mem_univ _⟩)]
  simp only [↓reduceIte,h,h.symm,one_mul,mul_one,← mul_assoc]
  congr 1
  have he : (∏ i ∈ (univ.erase x).erase y, ((if i = x then U else 1) *
      (if i = y then V else 1)) (σ i) (τ i)) =
      ∏ i ∈ (univ.erase x).erase y, (if σ i = τ i then (1:ℂ) else 0) := by
    refine prod_congr rfl fun i hi => ?_
    simp only [mem_erase] at hi
    simp [hi.1,hi.2.1,Matrix.one_apply]
  rw [he,prod_boole]
  simp [and_imp]

theorem dot_entry (a b c d : Bool) :
    (if a = d ∧ b = c then (1:ℂ) else 0) =
    1/2 * ((1:Two) a c * (1:Two) b d) +
    2 * (sx a c * sx b d + sy a c * sy b d + sz a c * sz b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [sx,sy,sz,charge,pauliX,pauliY,Matrix.one_apply,diagonal_apply] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem pair_dot {x y : α} (h : x ≠ y) :
    pair x y = (1/2:ℂ) • (1:Op α) +
      (2:ℂ) • (place x sx * place y sx + place x sy * place y sy + place x sz * place y sz) := by
  ext σ τ
  have he : σ = swapSpin x y τ ↔
      (σ x = τ y ∧ σ y = τ x) ∧ ∀ i, i ≠ y ∧ i ≠ x → σ i = τ i := by
    constructor
    · rintro rfl
      exact ⟨by simp [swapSpin],fun i hi => by simp [swapSpin,Equiv.swap_apply_of_ne_of_ne hi.2 hi.1]⟩
    rintro ⟨⟨hx,hy⟩,ho⟩
    funext i
    by_cases h₁ : i=x
    · simp [swapSpin,h₁,hx]
    by_cases h₂ : i=y
    · simp [swapSpin,h₂,hy]
    simp [swapSpin,Equiv.swap_apply_of_ne_of_ne h₁ h₂,ho i ⟨h₂,h₁⟩]
  have hi := two_site h 1 1 σ τ
  simp only [map_one,mul_one] at hi
  simp only [pair,Matrix.of_apply,he,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    hi,two_site h]
  by_cases hh : ∀ i, i ≠ y ∧ i ≠ x → σ i = τ i
  · simpa only [eq_true hh, and_true,↓reduceIte,mul_one] using
      dot_entry (σ x) (σ y) (τ x) (τ y)
  · simp only [eq_false hh, and_false, ↓reduceIte,mul_zero,add_zero]

end Dyson.Core.Packing
