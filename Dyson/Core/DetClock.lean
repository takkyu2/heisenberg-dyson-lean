module
public import Dyson.Core.DetTaylor
public import Dyson.Core.Gates

/-! A continuous Poisson clock on each site pair preserves all minors.
Forced shifts and finite Bernoulli layers can be inserted independently
between clock intervals using Exact.chain. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix NormedSpace

variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E]
  [Fintype ι] [DecidableEq ι]

def liftM := Complex.ofRealHom.mapMatrix (m := α)

theorem liftM_linked {A B : M α} (h : Linked A B) : Linked (liftM A) (liftM B) := by
  obtain ⟨u,v,rfl⟩ := h
  refine ⟨fun i => (u i:ℂ), fun i => (v i:ℂ),?_⟩
  rw [map_add]
  congr 1
  ext i j
  simp [liftM, RingHom.mapMatrix_apply, vecMulVec_apply]

omit [Fintype E] in
theorem liftM_ordered (F : E → M α) (n : ℕ) (w : Fin n → E) :
    liftM (ordered F n w) = ordered (liftM ∘ F) n w := by
  induction n with
  | zero => simp [ordered]
  | succ n ih => rw [ordered, map_mul, ih]; rfl

theorem lift_det (D : M ι) (P : Matrix ι α ℝ) (Q : Matrix α ι ℝ) (A : M α) :
    ((D + P*A*Q).det : ℂ) =
      (liftM D + P.map Complex.ofRealHom * liftM A * Q.map Complex.ofRealHom).det := by
  change Complex.ofRealHom (D + P*A*Q).det = _
  rw [RingHom.map_det, map_add]
  simp only [liftM, RingHom.mapMatrix_apply, Matrix.map_mul]

def generator (F : E → M α) := ∑ e, (F e-1)

open scoped Matrix.Norms.Operator in
theorem lift_exp (X : M α) :
    liftM (exp X) = exp (liftM X) := by
  let φ : M α →ₐ[ℝ] CM α := (Algebra.ofId ℝ ℂ).mapMatrix
  exact NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional X

theorem lift_flow (F : E → M α) (s : ℝ) :
    liftM (exp (s • generator F)) = exp ((s:ℂ) • gen (liftM ∘ F)) := by
  rw [lift_exp]
  have hs (A : M α) : liftM (s • A) = (s:ℂ) • liftM A := by
    ext i j; simp [liftM, RingHom.mapMatrix_apply]
  simp only [hs, generator, map_sum, map_sub, map_one, gen, Function.comp_apply]

theorem det_clock {F : E → M α} (h : ∀ e, Linked 1 (F e)) (D : M ι)
    (P : Matrix ι α ℝ) (Q : Matrix α ι ℝ) (s : ℝ) :
    HasSum (fun n : ℕ => wordWeight E s n *
        ∑ w : Fin n → E, (D + P * ordered F n w * Q).det)
      (D + P * exp (s • generator F) * Q).det := by
  have hf (e : E) : Linked 1 ((liftM ∘ F) e) := by
    simpa only [map_one, Function.comp_apply] using liftM_linked (h e)
  apply Complex.hasSum_ofReal.mp
  have he := det_clock_complex hf (liftM D) (P.map Complex.ofRealHom)
    (Q.map Complex.ofRealHom) s
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, lift_det, liftM_ordered, lift_flow]
  convert he using 1
  funext n
  simp only [wordWeight, vacuum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm (Fintype.card E : ℂ)]

def clock (F : E → M α) (s : ℝ) : Expect α :=
  fun f => ∑' n : ℕ, wordWeight E s n * ∑ w : Fin n → E, f (ordered F n w)

theorem clock_exact {F : E → M α} (h : ∀ e, Linked 1 (F e)) (s : ℝ) :
    Exact (clock F s) (exp (s • generator F)) := fun D P Q => (det_clock h D P Q s).tsum_eq

omit [Fintype E] in
theorem ordered_wire (b : E → Lift α) (t : ℝ) (n : ℕ) (w : Fin n → E) :
    ordered (wire t ∘ b) n w = wire t (word b n w) := by
  induction n with
  | zero => simp [ordered, word]
  | succ n ih => rw [ordered, word, wire_follow, ih]; rfl

theorem torus_minors {L : ℕ} [NeZero L] (hL : 3 ≤ L) (s t : ℝ)
    (x y : ι → Site L) :
    (∑' n : ℕ, wordWeight (Edge L) s n * ∑ w : Fin n → Edge L,
        ((wire t (path n w)).submatrix x y).det) =
      ((exp (s • generator (wire t ∘ bond))).submatrix x y).det := by
  have h := Exact.minor (clock_exact (F := wire t ∘ bond) (bond_linked hL t) s) x y
  simpa only [clock, ordered_wire, path] using h

end Dyson.Core.Network
