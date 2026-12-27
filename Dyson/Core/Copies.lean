module
public import Dyson.Core.Spectral

/-! Factorization of an arbitrary finite number of independent quantum
systems. Tensor products are indexed by the function space of local states. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Quantum
open Matrix NormedSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def many (f : κ → Mat ι) : Mat (κ → ι) := Matrix.of fun x y => ∏ k, f k (x k) (y k)

omit [DecidableEq ι] in
theorem many_mul (f g : κ → Mat ι) :
    many f * many g = many (fun k => f k * g k) := by
  ext x y
  simp only [Matrix.mul_apply, many, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k j => f k (x k) j * g k j (y k))).symm

omit [Fintype ι] [DecidableEq κ] in
@[simp] theorem many_one : many (fun _ : κ => (1 : Mat ι)) = 1 := by
  ext x y
  simp only [many, Matrix.of_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

omit [DecidableEq ι] in
theorem many_trace (f : κ → Mat ι) : trace (many f) = ∏ k, trace (f k) :=
  (Fintype.prod_sum (fun k j => f k j j)).symm

def single (k : κ) (A : Mat ι) : Mat (κ → ι) := many (fun j => if j = k then A else 1)

omit [Fintype ι] in
theorem single_apply (k : κ) (A : Mat ι) (x y : κ → ι) :
    single k A x y =
      A (x k) (y k) * (∏ j ∈ Finset.univ.erase k, if x j = y j then (1:ℂ) else 0) := by
  unfold single many
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by
    rw [ite_eq_right (Finset.mem_erase.mp hj).1, Matrix.one_apply])

def place (k : κ) : Mat ι →ₐ[ℂ] Mat (κ → ι) where
  toFun := single k
  map_zero' := by ext; simp [single_apply]
  map_add' _ _ := by ext; simp [single_apply, add_mul]
  map_one' := by simp [single]
  map_mul' A B := by
    unfold single
    rw [many_mul]
    congr 1
    funext j
    by_cases he : j = k <;> simp [he]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h1 : single k (1 : Mat ι) = 1 := by simp [single]
    conv_rhs => rw [← h1]
    ext x y; simp [single_apply, mul_assoc]

theorem place_apply (k : κ) (A : Mat ι) (x y : κ → ι) :
    place k A x y = A (x k) (y k) *
      (∏ j ∈ Finset.univ.erase k, if x j = y j then (1:ℂ) else 0) :=
  single_apply _ _ _ _

open scoped Matrix.Norms.Operator in
theorem place_exp (k : κ) (A : Mat ι) : exp (place k A) = place k (exp A) :=
  (NormedSpace.map_exp (place (ι := ι) k)
    (place (ι := ι) k).toLinearMap.continuous_of_finiteDimensional A).symm

theorem place_commute {k j : κ} (h : k ≠ j) (A B : Mat ι) :
    Commute (place k A) (place j B) := by
  change single k A * single j B = single j B * single k A
  rw [single,single,many_mul,many_mul]
  congr 1
  funext t
  by_cases ht : t = k
  · simp [ht, h]
  · simp [ht]

theorem exp_finite_sum (s : Finset κ) (f : κ → Mat ι) :
    exp (∑ k ∈ s, place k (f k)) = many (fun k => if k ∈ s then exp (f k) else 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hc : Commute (place k (f k)) (∑ j ∈ s, place j (f j)) := by
      change _ * _ = _ * _
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj =>
        (place_commute (show k ≠ j from fun he => hk (he ▸ hj)) _ _).eq)
    rw [Finset.sum_insert hk, Matrix.exp_add_of_commute _ _ hc, ih, place_exp]
    change single k (exp (f k)) * _ = _
    rw [single, many_mul]
    congr 1
    funext j
    by_cases he : j = k <;> simp [he, hk]

def copies (κ : Type) [Fintype κ] [DecidableEq κ] (A : Mat ι) := ∑ k : κ, place k A

theorem copies_exp (A : Mat ι) : exp (copies κ A) = many (fun _ : κ => exp A) := by
  have h := exp_finite_sum (Finset.univ : Finset κ) (fun _ => A)
  simp only [Finset.mem_univ, ↓reduceIte] at h
  exact h

theorem copies_trace (A : Mat ι) : trace (exp (copies κ A)) = trace (exp A) ^ Fintype.card κ := by
  rw [copies_exp, many_trace, Finset.prod_const, Finset.card_univ]

theorem copies_logZ {A : Mat ι} (ha : A.IsHermitian) :
    logZ (copies κ A) = Fintype.card κ * logZ A := by
  rw [logZ, trExp, copies_trace, ← trExp_trace ha, ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.log_pow, logZ]

open scoped Matrix.Norms.Operator in
theorem logZ_reindex (e : ι ≃ κ) (A : Mat ι) :
    logZ (Matrix.reindexAlgEquiv ℂ ℂ e A) = logZ A := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have h := NormedSpace.map_exp φ φ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional A
  change Real.log (trace (exp (φ A))).re = _
  have he : trace (φ (exp A)) = trace (exp A) :=
    Equiv.sum_comp e.symm (fun i => exp A i i)
  exact congrArg (fun z : ℂ => Real.log z.re) ((congrArg trace h.symm).trans he)

end Dyson.Core.Quantum
