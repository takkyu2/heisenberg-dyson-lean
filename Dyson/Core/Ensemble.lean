module
public import Dyson.Core.RankOne

/-! Determinant averaging for a network. The order of matrix factors
is the order of traversal, with the starting point indexing a row. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

abbrev M (α : Type) := Matrix α α ℝ
abbrev Expect (α : Type) := (M α → ℝ) → ℝ

variable {α β ι : Type} [Fintype α]

/-- The test includes arbitrary constant blocks, arbitrary cuts, and
independent matrices before and after the random network. -/
def Exact (μ : Expect α) (K : M α) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ (D : M ι)
    (P : Matrix ι α ℝ) (Q : Matrix α ι ℝ),
    μ (fun A => (D + P*A*Q).det) = (D + P*K*Q).det

def fixed (A : M α) : Expect α := fun f => f A
def coin (p : ℝ) (A B : M α) : Expect α := fun f => (1-p)*f A + p*f B
def chain (μ ν : Expect α) : Expect α := fun f => μ fun A => ν fun B => f (A*B)

theorem fixed_exact (A : M α) : Exact (fixed A) A := fun _ _ _ => rfl

theorem coin_exact {A B : M α} (h : Linked A B) (p : ℝ) :
    Exact (coin p A B) (blend p A B) :=
  fun D P Q => (det_gate h p D P Q).symm

theorem Exact.chain {μ ν : Expect α} {K H : M α} (hu : Exact μ K) (hv : Exact ν H) :
    Exact (chain μ ν) (K*H) := by
  intro ι _ _ D P Q
  have he (A : M α) :
      ν (fun B => (D + P*(A*B)*Q).det) = (D+P*A*(H*Q)).det := by
    simp_rw [← Matrix.mul_assoc]
    exact hv D (P*A) Q
  simp only [Network.chain, he]
  rw [hu D P (H*Q)]
  simp only [Matrix.mul_assoc]

def select (s : ι → α) : Matrix ι α ℝ := by
  classical
  exact Matrix.of (fun i j => if j = s i then 1 else 0)

theorem sandwich [DecidableEq α] (s : ι → α) (t : β → α) (A : M α) :
    select s * A * (select t)ᵀ = A.submatrix s t := by
  ext i j
  simp [Matrix.mul_apply, select]

variable {μ : Expect α} {K : M α}

theorem Exact.minor [DecidableEq α] [Fintype ι] [DecidableEq ι] (h : Exact μ K)
    (s t : ι → α) :
    μ (fun A => (A.submatrix s t).det) = (K.submatrix s t).det := by
  have he := h 0 (select s) (select t)ᵀ
  simpa only [zero_add, sandwich] using he

theorem Exact.entry [DecidableEq α] (h : Exact μ K) (i j : α) :
    μ (fun A => A i j) = K i j := by
  simpa [Matrix.det_unique] using h.minor (fun _ : Unit => i) (fun _ : Unit => j)

theorem Exact.offset [DecidableEq α] (h : Exact μ K) (A B : M α) :
    μ (fun X => (A - B*X).det) = (A-B*K).det := by
  simpa only [mul_one, neg_mul, sub_eq_add_neg] using h A (-B) 1

theorem Exact.resolvent [DecidableEq α] (h : Exact μ K) (z : ℝ) :
    μ (fun X => (1 - z • X).det) = (1-z • K).det := by
  simpa only [Matrix.smul_mul, one_mul] using h.offset 1 (z • (1 : M α))

theorem Exact.resolvent_entry [DecidableEq α] (h : Exact μ K) (z t : ℝ) (i j : α) :
    μ (fun X => (1 + t • Matrix.single i j 1 - z • X).det) =
      (1 + t • Matrix.single i j 1 - z • K).det := by
  simpa only [Matrix.smul_mul, one_mul] using h.offset (1 + t • Matrix.single i j 1) (z • (1 : M α))

theorem Exact.limit
    {δ : Type} {F : Filter δ} [F.NeBot] {u : δ → Expect α} {k : δ → M α}
    (he : ∀ n, Exact (u n) (k n))
    (hm : ∀ f, Filter.Tendsto (fun n => u n f) F (nhds (μ f)))
    (hk : ∀ i j, Filter.Tendsto (fun n => k n i j) F (nhds (K i j))) :
    Exact μ K := by
  intro ι _ _ D P Q
  refine tendsto_nhds_unique (hm _) ?_
  unfold Exact at he
  simp only [he]
  have hu : Filter.Tendsto k F (nhds K) := by
    exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hk i))
  have hc : Continuous (fun (X : M α) => (D + P*X*Q).det) := by fun_prop
  exact (hc.tendsto K).comp hu

end Dyson.Core.Network
