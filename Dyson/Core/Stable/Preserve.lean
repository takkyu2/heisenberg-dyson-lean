module
public import Dyson.Core.Stable.Wires
public import Dyson.Core.Stable.ProductLimit
public import Dyson.Core.Stable.Evolution

/-! Every time interval preserves the full two-ended symbol.
The finite products converge on permutation space. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Network Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator

variable {α E : Type} [Fintype α] [DecidableEq α]

def Preserves (X : M (Equiv.Perm α)) :=
  ∀ w, Stable (symbol w) → Stable (symbol (vecMul w X))

theorem preserve_one : Preserves (1 : M (Equiv.Perm α)) := by
  intro w hw
  rwa [vecMul_one]

theorem preserve_pulse (τ : Equiv.Perm α) : Preserves (pulse τ) := by
  intro w hw
  rw [symbol_pulse]
  exact hw.relabel _

theorem preserve_mixture (i j : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Preserves (1+p • (pulse (Equiv.swap i j)-1)) := by
  intro w hw
  rw [symbol_mix,symbol_pulse,sumCongr_swap]
  exact hw.shuffle _ _ hp

variable {A B : M (Equiv.Perm α)}

theorem Preserves.mul (h : Preserves A) (k : Preserves B) : Preserves (A*B) := by
  intro w hw
  rw [← Matrix.vecMul_vecMul]
  exact k _ (h _ hw)

theorem Preserves.pow (h : Preserves A) (n : ℕ) : Preserves (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact preserve_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Preserves.limit {G : ℕ → M (Equiv.Perm α)} (h : ∀ᶠ n in atTop, Preserves (G n))
    (ht : Tendsto G atTop (𝓝 A)) : Preserves A := by
  classical
  intro w hw
  let F := fun n => if Preserves (G n) then symbol (vecMul w (G n)) else 0
  have hf (n) : Stable (F n) := by
    unfold F
    split
    next hn => exact hn w hw
    exact stable_zero
  refine Stable.limit (l := atTop) hf ?_
  intro z
  have hc : Continuous (fun X : M (Equiv.Perm α) => symbol (vecMul w X) z) := by
    unfold symbol Matrix.vecMul dotProduct
    fun_prop
  refine ((hc.tendsto A).comp ht).congr' ?_
  filter_upwards [h] with n hn
  simp [F,hn]

def swapP (x y : E → α) (e : E) := pulse (Equiv.swap (x e) (y e))

theorem preserve_ordered (x y : E → α) {s t : ℝ} (hp : s*t ∈ Set.Icc (0:ℝ) 1)
    (l : List E) : Preserves (orderedStep (swapP x y) s t l) := by
  induction l with
  | nil => exact preserve_one
  | cons e l ih => exact (preserve_mixture (x e) (y e) hp).mul ih

variable [Fintype E]

def evolve (x y : E → α) (s : ℝ) := exp (s • generator (swapP x y))

theorem preserve_clock (x y : E → α) {s : ℝ} (hs : 0 ≤ s) : Preserves (evolve x y s) := by
  refine Preserves.limit ?_ (ordered_limit (swapP x y) s)
  have ht : Tendsto (fun n : ℕ => s*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul s
  filter_upwards [ht.eventually_le_const zero_lt_one] with n hn
  exact (preserve_ordered x y ⟨mul_nonneg hs (by positivity),hn⟩ _).pow _

theorem Preserves.row (h : Preserves A) (σ : Equiv.Perm α) : Stable (symbol (A σ)) := by
  have he : symbol (Pi.single σ (1:ℝ)) = wires σ := by
    funext z; simp [symbol,Pi.single_apply,apply_ite Complex.ofReal]
  have ht := h (Pi.single σ 1) (by rw [he]; exact wires_stable σ)
  have hf : vecMul (Pi.single σ (1:ℝ)) A = A σ := by
    funext ρ; simp [Matrix.vecMul,dotProduct,Pi.single_apply]
  rwa [hf] at ht

theorem clock_symbol (x y : E → α) {s : ℝ} (hs : 0 ≤ s) :
    Stable (symbol (evolve x y s 1)) := (preserve_clock x y hs).row _

end Dyson.Core.HalfPlane
