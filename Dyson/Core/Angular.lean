module
public import Dyson.Core.Bounds
public import Dyson.Core.Copies
public import Dyson.Core.Tensor

/-! The Lie algebra of total spin, obtained from the local two by two
matrices in the product basis. The exchange Gibbs operator commutes
with every total one-site sum. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Angular
open Matrix Quantum NormedSpace

variable {α : Type} [Fintype α] [DecidableEq α]

def raise : Two := Matrix.of fun i j => if i = true ∧ j = false then 1 else 0
def lower : Two := Matrix.of fun i j => if i = false ∧ j = true then 1 else 0
def sz : Two := diagonal (fun i => (charge i : ℂ)/2)
def sx : Two := (1/2:ℂ) • pauliX
def sy : Two := (1/2:ℂ) • pauliY

theorem local_ud : raise * lower - lower * raise = sz + sz := by
  ext i j
  cases i <;> cases j <;>
    norm_num [raise, lower, sz, Matrix.mul_apply, diagonal_apply, charge]

theorem local_zu : sz * raise - raise * sz = raise := by
  ext i j
  cases i <;> cases j <;>
    norm_num [raise, sz, Matrix.mul_apply, diagonal_apply, charge]

@[simp] theorem raise_star : star raise = lower := by
  ext i j; cases i <;> cases j <;> simp [Matrix.star_apply, raise, lower]

@[simp] theorem lower_star : star lower = raise := by rw [← raise_star, star_star]

theorem copies_add (α : Type) [Fintype α] [DecidableEq α] (A B : Two) :
    copies α (A+B) = copies α A + copies α B := by
  simp only [copies, map_add, Finset.sum_add_distrib]

theorem copies_star (α : Type) [Fintype α] [DecidableEq α] (A : Two) :
    star (copies α A) = copies α (star A) := by
  rw [copies, copies, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext σ τ
  simp [Matrix.star_apply, place_apply, eq_comm]

theorem copies_bracket (α : Type) [Fintype α] [DecidableEq α] (A B : Two) :
    copies α A * copies α B - copies α B * copies α A = copies α (A*B - B*A) := by
  unfold copies
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ i : α, place i B), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
  · rw [map_sub, map_mul, map_mul]
  · intro j h
    rw [(place_commute h.symm A B).eq, sub_self]

theorem place_transport (a : Lift α) (A : Two) (i : α) :
    place (a.perm i) A * transport 0 a = transport 0 a * place i A := by
  ext σ τ
  obtain ⟨ρ,hρ⟩ := (paintEquiv a).surjective σ
  change paint a ρ = σ at hρ
  subst σ
  rw [mul_transport, transport_mul_zero, zero_mul, Complex.exp_zero, mul_one]
  change Quantum.single (a.perm i) A (paint a ρ) (paint a τ) = Quantum.single i A ρ τ
  unfold Quantum.single many
  rw [Matrix.of_apply, Matrix.of_apply, ← Equiv.prod_comp a.perm]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Equiv.apply_eq_iff_eq, paint_perm]

theorem copies_transport (a : Lift α) (A : Two) :
    Commute (copies α A) (transport 0 a) := by
  change _ * _ = _ * _
  rw [copies, Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp a.perm]
  exact Finset.sum_congr rfl (fun i _ => place_transport _ _ _)

theorem copies_gibbs {E : Type} [Fintype E] (b : E → Lift α) (s : ℂ) (A : Two) :
    Commute (copies α A) (exp (s • exchange b 0)) :=
  ((Commute.sum_right _ _ _ (fun e _ => copies_transport (b e) A)).smul_right s).exp_right

theorem copies_sz (α : Type) [Fintype α] [DecidableEq α] : copies α sz = Mz α := by
  ext σ τ
  rw [copies, Matrix.sum_apply, Mz, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst τ
    simp [place_apply, sz, mag, Finset.sum_div]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro i _
  rw [place_apply, sz, Matrix.diagonal_apply, Finset.prod_boole]
  by_cases hi : σ i = τ i
  · have hf : ¬ ∀ j ∈ Finset.univ.erase i, σ j = τ j := by
      intro he
      apply h
      funext j
      by_cases hj : j = i
      · rwa [hj]
      exact he j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    rw [ite_eq_right hf, mul_zero]
  · rw [ite_eq_right hi, zero_mul]

def U (α : Type) [Fintype α] [DecidableEq α] := copies α raise
def D (α : Type) [Fintype α] [DecidableEq α] := copies α lower

@[simp] theorem U_star : star (U α) = D α := by rw [U, D, copies_star, raise_star]
@[simp] theorem D_star : star (D α) = U α := by rw [D, U, copies_star, lower_star]
omit [DecidableEq α] in
@[simp] theorem Z_star : star (Mz α) = Mz α := (hermitian_real mag).eq

theorem ud : U α * D α - D α * U α = Mz α + Mz α := by
  rw [U, D, copies_bracket, local_ud, copies_add, copies_sz]

theorem zu : Mz α * U α - U α * Mz α = U α := by
  rw [U, ← copies_sz α, copies_bracket, local_zu]

theorem zd : D α * Mz α - Mz α * D α = D α := by
  simpa only [star_sub, star_mul, U_star, Z_star] using congrArg star (zu (α := α))

end Dyson.Core.Angular
