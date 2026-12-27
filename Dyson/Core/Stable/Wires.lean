module
public import Dyson.Core.Stable.Mark
public import Dyson.Core.Submarkov

/-! Multiaffine wire symbol before any of the internal wires are closed.
Values at left ports mark the inputs, those at right ports mark the outputs. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function Finset Network Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def line (σ : Equiv.Perm α) (z : α ⊕ α → ℂ) (i : α) :=
  z (.inl i) + z (.inr (σ i))

def wires (σ : Equiv.Perm α) : Symbol (α ⊕ α) := fun z => ∏ i, line σ z i

theorem wires_stable (σ : Equiv.Perm α) : Stable (wires σ) := by
  refine ⟨?_,Or.inr ?_⟩
  · intro z i
    let k : α := Sum.elim id σ.symm i
    have he (j : α) (hj : j ≠ k) (t : ℂ) :
        line σ (update z i t) j = line σ z j := by
      have ha : Sum.inl j ≠ i := fun h => hj (congrArg (Sum.elim id σ.symm) h)
      have hb : Sum.inr (σ j) ≠ i := fun h => hj (by
        simpa only [Sum.elim_inr, σ.symm_apply_apply] using congrArg (Sum.elim id σ.symm) h)
      simp [line,ha,hb]
    have hk (t : ℂ) : line σ (update z i t) k = line σ (update z i 0) k + t := by
      unfold k; cases i <;> simp [line,add_comm]
    let b := ∏ j ∈ univ.erase k, line σ z j
    refine ⟨line σ (update z i 0) k * b,b,?_⟩
    intro t
    have hc : (∏ j ∈ univ.erase k, line σ (update z i t) j) = b :=
      prod_congr rfl (fun j hj => he j (mem_erase.mp hj).1 t)
    rw [wires, ← Finset.prod_erase_mul _ _ (mem_univ k),hc,hk]
    ring
  · intro z hz
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    have he : 0 < (line σ z i).im := by rw [line,add_im]; exact add_pos (hz _) (hz _)
    exact fun h => by simp [h] at he

def symbol (w : Equiv.Perm α → ℝ) : Symbol (α ⊕ α) :=
  fun z => ∑ σ, (w σ:ℂ)*wires σ z

def pulse (σ : Equiv.Perm α) := route (Equiv.mulLeft σ)

omit [DecidableEq α] in
theorem shift (σ τ : Equiv.Perm α) (z : α ⊕ α → ℂ) :
    wires (τ*σ) z = wires σ (z ∘ Equiv.sumCongr (Equiv.refl α) τ) := by
  simp [wires,line]

theorem vec_pulse (w : Equiv.Perm α → ℝ) (τ σ : Equiv.Perm α) :
    vecMul w (pulse τ) σ = w (τ⁻¹ * σ) := by
  have he (ρ : Equiv.Perm α) : τ * ρ = σ ↔ ρ = τ⁻¹ * σ := by
    exact eq_inv_mul_iff_mul_eq.symm
  simp [Matrix.vecMul,dotProduct,pulse,route,he]

theorem symbol_pulse (w : Equiv.Perm α → ℝ) (τ : Equiv.Perm α) :
    symbol (vecMul w (pulse τ)) =
      fun z => symbol w (z ∘ Equiv.sumCongr (Equiv.refl α) τ) := by
  funext z
  dsimp only [symbol]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => Complex.ofReal (vecMul w (pulse τ) σ) * wires σ z)]
  simp only [Equiv.coe_mulLeft,vec_pulse,inv_mul_cancel_left,shift]

omit [Fintype α] in
theorem sumCongr_swap (i j : α) :
    Equiv.sumCongr (Equiv.refl α) (Equiv.swap i j) =
      Equiv.swap (Sum.inr i) (Sum.inr j) := by
  ext x
  cases x with
  | inl x => simp [Equiv.swap_apply_def]
  | inr x =>
    by_cases hi : x = i
    · subst x; simp
    by_cases hj : x = j
    · subst x; simp
    simp [Equiv.swap_apply_def,hi,hj]

theorem symbol_mix (w : Equiv.Perm α → ℝ) (τ : Equiv.Perm α) (p : ℝ) :
    symbol (vecMul w (1+p • (pulse τ - 1))) =
      fun z => mix p (symbol w z) (symbol (vecMul w (pulse τ)) z) := by
  funext z
  simp only [vecMul_add,vecMul_smul,vecMul_sub,vecMul_one, symbol,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ofReal_add,ofReal_mul,
    ofReal_sub,mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Dyson.Core.HalfPlane
