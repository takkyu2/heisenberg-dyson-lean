module
public import Dyson.Core.HoleHeat
public import Dyson.Core.Killing

/-! Concatenating exact heat intervals and forced bijections. The cost
is evaluated on the propagated function in each individual interval. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset

inductive Piece (α : Type) : Type 1 where
  | move (σ : Equiv.Perm α)
  | heat {E : Type} [Fintype E] (x y : E → α) (t : ℝ) (ht : 0 ≤ t)

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem route_transpose (σ : Equiv.Perm α) : (route σ)ᵀ = route σ.symm := by
  ext i j
  have he : σ j = i ↔ σ.symm i = j := by rw [← Equiv.eq_symm_apply,eq_comm]
  simp [route,he]

theorem route_submarkov (σ : Equiv.Perm α) : Submarkov (route σ) :=
  (route_routing σ).submarkov

def Piece.layer : Piece α → Layer α
  | .move σ => .deterministic (route σ) (route_routing σ)
  | @Piece.heat _ _ _ x y t ht => .interval x y t ht

def Piece.rev : Piece α → Piece α
  | .move σ => .move σ.symm
  | @Piece.heat _ _ _ x y t ht => .heat x y t ht

theorem Piece.transpose (p : Piece α) : p.layer.kernelᵀ = p.rev.layer.kernel := by
  cases p with
  | move σ => exact route_transpose σ
  | heat x y t ht => exact net_self x y t

def Piece.cost (v : α → ℝ) : Piece α → ℝ
  | .move _ => 0
  | @Piece.heat _ _ _ x y t _ => ∫ r in (0:ℝ)..t, gradient x y (net x y r *ᵥ v)

theorem Piece.loss (p : Piece α) (v : α → ℝ) :
    2 * p.cost v = v ⬝ᵥ v - (p.layer.kernel *ᵥ v) ⬝ᵥ (p.layer.kernel *ᵥ v) := by
  cases p with
  | move σ =>
    change 2 * (0:ℝ) = v ⬝ᵥ v - (route σ *ᵥ v) ⬝ᵥ (route σ *ᵥ v)
    simp only [dotProduct, route_mulVec, Equiv.sum_comp σ (fun i => v i * v i),sub_self,mul_zero]
  | heat x y t ht => exact dissipate x y v t

def period : List (Piece α) → Layer α
  | [] => .deterministic 1 routing_one
  | p::l => p.layer.seq (period l)

def loss (v : α → ℝ) : List (Piece α) → ℝ
  | [] => 0
  | p::l => loss v l + p.cost ((period l).kernel *ᵥ v)

theorem period_append (l m : List (Piece α)) :
    (period (l++m)).kernel = (period l).kernel * (period m).kernel := by
  induction l with
  | nil => simp [period,Layer.deterministic]
  | cons p l ih =>
    change p.layer.kernel * (period (l++m)).kernel = (p.layer.kernel * (period l).kernel) * _
    rw [ih, Matrix.mul_assoc]

def reverse (l : List (Piece α)) := l.reverse.map Piece.rev

theorem period_transpose (l : List (Piece α)) :
    (period l).kernelᵀ = (period (reverse l)).kernel := by
  induction l with
  | nil => simp [period,Layer.deterministic,reverse]
  | cons p l ih =>
    have he : reverse (p::l) = reverse l ++ [p.rev] := by simp [reverse]
    rw [he,period_append]
    change (p.layer.kernel * (period l).kernel)ᵀ =
      (period (reverse l)).kernel * (p.rev.layer.kernel * 1)
    rw [Matrix.transpose_mul,ih,Piece.transpose,mul_one]

theorem period_mass (l : List (Piece α)) : Submarkov (period l).kernelᵀ := by
  rw [period_transpose]
  exact (period _).submarkov

theorem period_loss (l : List (Piece α)) (v : α → ℝ) :
    2 * loss v l = v ⬝ᵥ v - ((period l).kernel *ᵥ v) ⬝ᵥ ((period l).kernel *ᵥ v) := by
  induction l with
  | nil => simp [loss,period,Layer.deterministic]
  | cons p l ih =>
    rw [loss,mul_add,ih,p.loss,Matrix.mulVec_mulVec]
    exact sub_add_sub_cancel _ _ _

theorem loss_nonneg (l : List (Piece α)) (v : α → ℝ) : 0 ≤ loss v l := by
  have h := (period l).submarkov.l2 (period_mass l) v
  linarith [period_loss l v]

/-- First-return comparison bound along a killed period, allowing z = 0. -/
theorem period_budget (l : List (Piece α)) (v : α → ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    z * loss v l ≤ energy (period l).kernel z v ∧
      z * loss v (reverse l) ≤ energy (period l).kernel z v := by
  have he (m : List (Piece α)) : z * loss v m ≤ energy (period m).kernel z v := by
    have hd := energy_drop (period m).kernel hz v
    rw [← period_loss] at hd
    linarith
  exact ⟨he _,by simpa only [← period_transpose,energy_transpose] using he (reverse l)⟩

end Dyson.Core.Network
