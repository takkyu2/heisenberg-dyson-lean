module
public import Dyson.Core.Condition

/-! Add identity wires without changing the internal randomness. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {D : Type} (I : Type) [DecidableEq I]

def bypass (A : M D) : M (D ⊕ I) := fromBlocks A 0 0 1

theorem Routing.bypass {X : M D} (h : Routing X) : Routing (bypass I X) := by
  rintro (i|i)
  · rcases h i with hi|⟨j,hj,ho⟩
    · exact Or.inl (by rintro (k|k) <;> simp [Network.bypass,hi])
    refine Or.inr ⟨Sum.inl j,hj,?_⟩
    rintro (k|k) hk
    · exact ho k (fun he => hk (congrArg Sum.inl he))
    · rfl
  · refine Or.inr ⟨Sum.inr i,by simp [Network.bypass],?_⟩
    rintro (k|k) hk
    · rfl
    · simp only [ne_eq, Sum.inr.injEq] at hk
      simp [Network.bypass, Ne.symm hk]

variable [Fintype D] [Fintype I]

theorem bypass_mul {ι : Type} (P : Matrix ι (D ⊕ I) ℝ) (Q : Matrix (D ⊕ I) ι ℝ)
    (X : M D) :
    P * bypass I X * Q =
      P.submatrix id Sum.inr * Q.submatrix Sum.inr id +
      P.submatrix id Sum.inl * X * Q.submatrix Sum.inl id := by
  have hp : P = fromCols (P.submatrix id Sum.inl) (P.submatrix id Sum.inr) := by
    ext i j; cases j <;> rfl
  have hq : Q = fromRows (Q.submatrix Sum.inl id) (Q.submatrix Sum.inr id) := by
    ext i j; cases i <;> rfl
  conv_lhs => rw [hp,hq,bypass,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
  exact add_comm _ _

theorem Exact.bypass {μ : Expect D} {K : M D} (h : Exact μ K) :
    Exact (fun f => μ (fun X => f (bypass I X))) (bypass I K) := by
  intro ι _ _ A P Q
  simp only [bypass_mul, ← add_assoc]
  exact h _ _ _

variable [DecidableEq D]

def Layer.bypass (a : Layer D) : Layer (D ⊕ I) where
  average := fun f => a.average fun X => f (Network.bypass I X)
  kernel := Network.bypass I a.kernel
  prior :=
    { const := a.prior.const
      sub := fun f g => a.prior.sub (fun X => f (Network.bypass I X))
        (fun X => g (Network.bypass I X))
      scale := fun c f => a.prior.scale c (fun X => f (Network.bypass I X))
      mono := fun h => a.prior.mono fun _ hx => h _ (hx.bypass I) }
  exact := Exact.bypass I a.exact

end Dyson.Core.Network
