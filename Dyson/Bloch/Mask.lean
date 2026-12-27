module
public import Dyson.Bloch.Loss

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network

def shut (B : Finset (Site L)) : RM (Site L) :=
  diagonal fun i => if i ∈ B then 0 else 1

def trim (B : Finset (Site L)) (K : RM (Site L)) := shut B * K

variable {B C : Finset (Site L)} {K : RM (Site L)} {p d : ℝ}

theorem trim_apply (B : Finset (Site L)) (K : RM (Site L)) (i j) :
    trim B K i j = if i ∈ B then 0 else K i j := by
  rw [trim,shut,diagonal_mul]; split <;> simp

theorem trim_below (h : Submarkov K) (B : Finset (Site L)) : Below (trim B K) K := by
  intro i j; rw [trim_apply]; split
  · exact ⟨le_rfl,h.nonneg _ _⟩
  · exact ⟨h.nonneg _ _,le_rfl⟩

theorem trim_move (h : Flow B C K) : shut B * K = K * shut C := by
  ext i j
  rw [shut,shut,diagonal_mul,mul_diagonal]
  by_cases hh : K i j = 0
  · simp [hh]
  · simp only [h.across _ _ hh,mul_comm]

theorem trim_flow (h : Flow B C K) : Flow B C (trim B K) := by
  have he := trim_below h.forward B
  refine ⟨⟨he.nonneg,fun i => (sum_le_sum (fun j _ => (he i j).2)).trans (h.forward.total i)⟩,
    ⟨fun i j => he.nonneg j i,fun i =>
      (sum_le_sum (fun j _ => (he j i).2)).trans (h.backward.total i)⟩,?_⟩
  intro i j hi
  rw [trim_apply] at hi
  split at hi
  · contradiction
  exact h.across _ _ hi

theorem shut_idem (B : Finset (Site L)) : shut B * shut B = shut B := by
  rw [shut,diagonal_mul_diagonal]; congr 1; ext; split <;> simp

theorem trim_mul (h : Flow B C K) (U : RM (Site L)) :
    trim B K * trim C U = trim B (K*U) := by
  rw [trim,trim,trim,← mul_assoc,trim_move h,mul_assoc K,shut_idem,
    ← trim_move h,mul_assoc]

theorem shut_vec (B : Finset (Site L)) (f : Site L → ℝ) (i) :
    (shut B *ᵥ f) i = if i ∈ B then 0 else f i := by
  rw [shut,mulVec_diagonal]; split <;> simp

theorem shut_norm (B : Finset (Site L)) (f : Site L → ℝ) :
    norm2 (shut B *ᵥ f) + blocked B f = norm2 f := by
  have ht : blocked B f = ∑ i, if i ∈ B then f i ^ 2 else 0 := by simp [blocked]
  rw [ht,norm2,norm2,dotProduct,dotProduct,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [shut_vec]; split <;> simp [sq]

theorem shut_energy (B : Finset (Site L)) (f : Site L → ℝ) :
    dirichlet B (shut B *ᵥ f) = dirichlet B f := by
  refine sum_congr rfl fun e _ => ?_
  unfold edgeEnergy
  split
  next h => simp [shut_vec,h.1,h.2]
  rfl

theorem signed_trim (h : SharpStep p d B K) (hp : p ≤ 1/2)
    {f : Site L → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    2*p*effort B f ≤ norm2 f - norm2 ((trim B K)ᵀ *ᵥ f) + 10*d := by
  have ht := h (shut B *ᵥ f) (fun i => by rw [shut_vec]; split; simp; exact hf i)
  rw [shut_energy] at ht
  have he : (shut B)ᵀ = shut B := by simp [shut]
  rw [trim,transpose_mul,← Matrix.mulVec_mulVec,he,effort]
  have hb : 0 ≤ blocked B f := sum_nonneg fun _ _ => sq_nonneg _
  linarith [shut_norm B f,mul_le_mul_of_nonneg_right hp hb]

end Dyson.Bloch
