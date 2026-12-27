module
public import Dyson.Core.Circuit

/-! The off-diagonal port probe is an augmented determinant of the
same network, not a product of two independently averaged minors. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {D I : Type}

def inside (X : M (D ⊕ I)) := X.submatrix Sum.inl Sum.inl
def leave (X : M (D ⊕ I)) := X.submatrix Sum.inl Sum.inr
def enter (X : M (D ⊕ I)) := X.submatrix Sum.inr Sum.inl
def outside (X : M (D ⊕ I)) := X.submatrix Sum.inr Sum.inr

def port (D : Type) (i : I) : D ⊕ Unit → D ⊕ I := Sum.elim Sum.inl (fun _ => Sum.inr i)

theorem port_injective (i : I) : Function.Injective (port D i) := by
  rintro (x|x) (y|y) <;> simp [port]

def augment (X : M (D ⊕ I)) (i j : I) := X.submatrix (port D i) (port D j)

theorem inside_routing {X : M (D ⊕ I)} (h : Routing X) : Routing (inside X) :=
  h.sub _ _ Sum.inl_injective

theorem augment_routing {X : M (D ⊕ I)} (h : Routing X) (i j : I) :
    Routing (augment X i j) := h.sub _ _ (port_injective j)

variable [Fintype D] [DecidableEq D]

def delta (X : M (D ⊕ I)) := (1-inside X).det

def passage (X : M (D ⊕ I)) : M I :=
  outside X + enter X * (1-inside X)⁻¹ * leave X

def probe (X : M (D ⊕ I)) (i j : I) := (1-augment X i j).det

omit [Fintype D] in
theorem augment_blocks (X : M (D ⊕ I)) (i j : I) :
    1 - augment X i j = fromBlocks (1 - inside X)
      (-replicateCol Unit (fun k => leave X k j))
      (-replicateRow Unit (enter X i)) (Matrix.of (fun _ _ : Unit => 1 - outside X i j)) := by
  ext x y
  cases x <;> cases y <;>
    simp [Matrix.one_apply, inside, enter, leave, outside, port, augment]

theorem probe_schur {X : M (D ⊕ I)} (h : delta X ≠ 0) (i j : I) :
    probe X i j = delta X * (1-passage X i j) := by
  let inst : Invertible (1-inside X) := Matrix.invertibleOfIsUnitDet (1-inside X) (isUnit_iff_ne_zero.mpr h)
  rw [probe, augment_blocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (n := Unit), Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  unfold delta passage
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  ring

theorem probe_closed {X : M (D ⊕ I)} (h : Routing X) (hc : ¬Acyclic (inside X)) (i j : I) :
    probe X i j = 0 :=
  (augment_routing h i j).det_zero (trapped_extends Sum.inl (fun _ _ => rfl) hc)

theorem probe_diff {X : M (D ⊕ I)} (h : Routing X) (i j : I) :
    delta X - probe X i j = delta X * passage X i j := by
  by_cases hc : Acyclic (inside X)
  · have hn : delta X ≠ 0 := by rw [delta, hc.det_one]; exact one_ne_zero
    rw [probe_schur hn]; ring
  · rw [probe_closed h hc, delta, (inside_routing h).det_zero hc, zero_mul, sub_zero]

variable [Fintype I] [DecidableEq I]

theorem Exact.compression {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {μ : Expect α} {K : M α} (h : Exact μ K) (u v : β → α) :
    μ (fun X => (1-X.submatrix u v).det) = (1-K.submatrix u v).det := by
  have he := h 1 (-(select u)) (select v)ᵀ
  simpa only [Matrix.neg_mul, sandwich, sub_eq_add_neg] using he

theorem Exact.delta {μ : Expect (D ⊕ I)} {K : M (D ⊕ I)} (h : Exact μ K) :
    μ Network.delta = Network.delta K := Exact.compression h Sum.inl Sum.inl

theorem Exact.probe {μ : Expect (D ⊕ I)} {K : M (D ⊕ I)} (h : Exact μ K) (i j : I) :
    μ (fun X => Network.probe X i j) = Network.probe K i j :=
  Exact.compression h (port D i) (port D j)

end Dyson.Core.Network
