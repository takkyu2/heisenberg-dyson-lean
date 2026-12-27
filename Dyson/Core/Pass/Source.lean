module
public import Dyson.Core.Pass.HeatLength

/-! Spreading a test set. The columns are disjoint in total mass
even after the kernels have been averaged. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network Real
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {α : Type} [Fintype α] [DecidableEq α]

def flag (S : Finset α) (x : α) : ℝ := if x ∈ S then 1 else 0

omit [Fintype α] in
theorem flag_bounded (S : Finset α) : Bounded (flag S) := by
  intro i; unfold flag; split <;> simp

theorem flag_dot (S : Finset α) (f : α → ℝ) : flag S ⬝ᵥ f = ∑ i ∈ S, f i := by
  simp [flag,dotProduct,ite_mul,sum_ite_mem]

theorem flag_push (S : Finset α) (K : M α) (j : α) :
    (Kᵀ *ᵥ flag S) j = ∑ i ∈ S, K i j := by
  simp [flag,mulVec,dotProduct,mul_ite,sum_ite_mem]

theorem flag_middle (S : Finset α) (U V : M α) :
    flag S ⬝ᵥ ((U*V) *ᵥ flag S) ≤
      (norm2 (Uᵀ *ᵥ flag S) + norm2 (V *ᵥ flag S))/2 := by
  rw [← mulVec_mulVec,← dot_transport]
  let w := Uᵀ *ᵥ flag S
  let u := V *ᵥ flag S
  have he := Network.square_nonneg (w-u)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u w] at he
  change w ⬝ᵥ u ≤ (w ⬝ᵥ w + u ⬝ᵥ u)/2
  linarith

omit [Fintype α] [DecidableEq α] in
theorem split_mass (S : Finset α) (P : α → Prop) [DecidablePred P] (v : α → ℝ)
    (hv : ∀ i, 0 ≤ v i) (h : ∑ i ∈ S, v i ≤ 1)
    {A : ℝ} (ha : ((S.filter P).card:ℝ) ≤ A) :
    (∑ i ∈ S, v i)^2 ≤ A * ∑ i ∈ S, v i^2 + 2*∑ i ∈ S, if P i then 0 else v i := by
  let U := S.filter P
  have ht := (cs_sum U v).trans
    (mul_le_mul ha (sum_le_sum_of_subset_of_nonneg (filter_subset P S) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans ha))
  have he : ∑ i ∈ S, v i = (∑ i ∈ U, v i) + ∑ i ∈ S, if P i then 0 else v i := by
    rw [show U = S.filter P from rfl,sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp
  have hu : ∑ i ∈ U, v i ≤ ∑ i ∈ S, v i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hv _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2 - ((∑ i ∈ S, v i) + ∑ i ∈ U, v i) by linarith)]

variable {L : ℕ} [NeZero L] {S : Finset (Site L)} {r : ℕ} {A : ℝ}

def Overlap (S : Finset (Site L)) (r : ℕ) (A : ℝ) :=
  ∀ j x, ((S ∩ ball x (20*radius r j)).card:ℝ) ≤ A * Dyson.Core.Geometry.multiplicity j

theorem Sparse_overlap {m : ℕ} (h : Sparse S) (hr : 20*r ≤ 2^m) :
    Overlap S r (allowance m) := fun _ x => h.large hr x _

theorem single_overlap (x : Site L) (r : ℕ) : Overlap {x} r 1 := by
  intro j y
  have he := card_le_card (inter_subset_left (s₁ := ({x} : Finset (Site L)))
    (s₂ := ball y (20*radius r j)))
  rw [card_singleton] at he
  rw [one_mul]
  exact (Nat.cast_le (α := ℝ) |>.mpr he).trans (by rw [Nat.cast_one]; exact one_le_pow₀ (by norm_num))

theorem Overlap.start (h : Overlap S r A) (j : Site L) :
    ((S.filter fun i => j ∈ ball i r).card:ℝ) ≤ A := by
  have he := h 0 j
  rw [radius_zero,Dyson.Core.Geometry.multiplicity,show 0/64 = 0 by decide,pow_zero,mul_one] at he
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨ht,hh⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨ht,mem_ball.mpr ((mem_ball.mp hh).symm.mono (by omega))⟩

theorem Overlap.norm (h : Overlap S r A) {K : M (Site L)}
    (hu : Submarkov K) (ht : Submarkov Kᵀ) :
    norm2 (Kᵀ *ᵥ flag S) ≤ A * (∑ i ∈ S, norm2 (K i)) + 2*∑ i ∈ S, leak (K i) i r := by
  have he (j : Site L) : ∑ i ∈ S, K i j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu.nonneg i j)).trans (ht.total j)
  have hs := sum_le_sum (s := univ) fun j _ => split_mass S (fun i => j ∈ ball i r)
    (fun i => K i j) (fun i => hu.nonneg _ _) (he j) (h.start j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  rw [sum_comm (s := univ) (t := S) (f := fun j i => K i j ^ 2),
    sum_comm (s := univ) (t := S) (f := fun j i => if j ∈ ball i r then 0 else K i j)] at hs
  simp only [norm2_eq,l2_sq,flag_push,leak]
  exact hs

end Dyson.Core.Pass
