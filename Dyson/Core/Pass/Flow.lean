module
public import Dyson.Core.Geometry.TorusBounds
public import Dyson.Core.ReturnEnergy

/-! A row kernel carries holes to holes, and its transpose reverses
this relation. Both mass inequalities are needed throughout. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network

variable {α : Type} [Fintype α]

def Bounded (v : α → ℝ) := ∀ i, v i ∈ Set.Icc (0:ℝ) 1

def norm2 (v : α → ℝ) := v ⬝ᵥ v

theorem norm2_eq (v : α → ℝ) : norm2 v = l2 univ v ^ 2 := by
  rw [l2_sq]; simp [norm2,dotProduct,sq]

theorem norm2_pos (v : α → ℝ) : 0 ≤ norm2 v := by rw [norm2_eq]; positivity

structure Flow (B C : Finset α) (K : M α) : Prop where
  forward : Submarkov K
  backward : Submarkov Kᵀ
  across : ∀ i j, K i j ≠ 0 → (i ∈ B ↔ j ∈ C)

variable {B C D : Finset α} {K U : M α} {v : α → ℝ}

theorem Flow.one [DecidableEq α] (B : Finset α) : Flow B B 1 := by
  refine ⟨Submarkov.one,by rw [transpose_one]; exact Submarkov.one,?_⟩
  intro i j h
  by_cases he : i = j
  · rw [he]
  · exact (h (Matrix.one_apply_ne he)).elim

theorem Flow.transpose (h : Flow B C K) : Flow C B Kᵀ :=
  ⟨h.backward,by rw [transpose_transpose]; exact h.forward,fun i j he => (h.across j i he).symm⟩

theorem Flow.seq (h : Flow B C K) (k : Flow C D U) : Flow B D (K*U) where
  forward := h.forward.mul k.forward
  backward := by rw [transpose_mul]; exact k.backward.mul h.backward
  across i j he := by
    rw [Matrix.mul_apply] at he
    obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨hh,hk⟩ := mul_ne_zero_iff.mp hl
    exact (h.across i l hh).trans (k.across l j hk)

theorem Flow.pos (h : Flow B C K) (hv : ∀ i, 0 ≤ v i) (i) : 0 ≤ (K *ᵥ v) i :=
  mulVec_positive h.forward.nonneg hv i

theorem Flow.bounded (h : Flow B C K) (hv : Bounded v) : Bounded (K *ᵥ v) :=
  fun i => ⟨h.pos (fun j => (hv j).1) i,(le_abs_self _).trans
    (h.forward.abs_mulVec v i zero_le_one fun j => by rw [abs_of_nonneg (hv j).1]; exact (hv j).2)⟩

theorem Flow.mass (h : Flow B C K) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, (K *ᵥ v) i ≤ ∑ i, v i := Submarkov.sum h.backward hv

theorem Flow.contract (h : Flow B C K) (v : α → ℝ) : norm2 (K *ᵥ v) ≤ norm2 v :=
  h.forward.l2 h.backward v

theorem row_bounded (h : Submarkov K) (i : α) : Bounded (K i) :=
  fun _ => ⟨h.nonneg _ _,h.le_one _ _⟩

theorem dot_transport (K : M α) (w f : α → ℝ) :
    (Kᵀ *ᵥ w) ⬝ᵥ f = w ⬝ᵥ (K *ᵥ f) := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]

theorem row_product (K U : M α) (i : α) : (K*U) i = Uᵀ *ᵥ K i := by
  funext j
  simp only [Matrix.mul_apply,mulVec,dotProduct,transpose_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {L : ℕ} [NeZero L] {P Q : Finset (Site L)} {W : M (Site L)}

theorem Flow.packet (h : Flow P Q W) {x : Site L} (hx : x ∉ P) : Packet Q (W x) :=
  ⟨h.forward.nonneg _,h.forward.total _,fun i he hi => hx ((h.across x i he).mpr hi)⟩

end Dyson.Core.Pass
