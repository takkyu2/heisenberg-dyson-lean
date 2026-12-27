module
public import Dyson.Core.Pass.Absorb

/-! Finite return functional. Time reversal cancels the energy
term without assuming the product of the layers is symmetric. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network

variable {α : Type} [Fintype α] [DecidableEq α]

def functional (S : Finset α) (U : M α) (z : ℝ) (v : α → ℝ) :=
  z * (flag S ⬝ᵥ (U *ᵥ flag S)) + z * (v ⬝ᵥ (U *ᵥ flag S)) +
    z * (v ⬝ᵥ (Uᵀ *ᵥ flag S)) - energy U z v

omit [DecidableEq α] in
theorem switch (U : M α) (v w : α → ℝ) : v ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ (Uᵀ *ᵥ v) := by
  rw [← dot_transport,dotProduct_comm]

variable {L r n k T : ℕ} [NeZero L] {p A z : ℝ} {S : Finset (Site L)}
variable {a : Track L} {v : Site L → ℝ}

namespace Track

theorem middle (a : Track L) (T : ℕ) (S : Finset (Site L)) :
    flag S ⬝ᵥ (a.pipe 0 (4*T) *ᵥ flag S) ≤
      (norm2 ((a.pipe 0 (2*T))ᵀ *ᵥ flag S) +
        norm2 (((a.back (4*T)).pipe 0 (2*T))ᵀ *ᵥ flag S))/2 := by
  have ht := a.turn (show 0+2*T ≤ 4*T by omega)
  rw [ht,transpose_transpose,show 4*T-0-2*T=2*T by omega,
    a.cut (show 2*T ≤ 4*T by omega),show 4*T-2*T=2*T by omega]
  exact flag_middle _ _ _

def heatPrice (A : ℝ) (K k : ℕ) :=
  2*fee*A*K*((16*massCoeff+1)/(k:ℝ)^3)

def constantPrice (L K : ℕ) [NeZero L] (z : ℝ) :=
  4*K*((K:ℝ)/(1-z))/Fintype.card (Site L)

def lossPrice (A : ℝ) (K : ℕ) := 2*fee*A*K+1/2

def errorPrice (A : ℝ) (T : ℕ) := (16*fee*A+2)/(T:ℝ)

def price (a : Track L) (S : Finset (Site L)) (k r n T : ℕ) (z A : ℝ) :=
  constantPrice L S.card z + heatPrice A S.card k +
    lossPrice A S.card * a.loss (4*T) +
    errorPrice A T * (a.cloud S r n T + (a.back (4*T)).cloud S r n T)

theorem price_eq (a : Track L) (S : Finset (Site L)) (k r n T : ℕ) (z A : ℝ) :
    a.price S k r n T z A = constantPrice L S.card z + a.share S k r n T A +
      (a.back (4*T)).share S k r n T A := by
  unfold price share provision bound heatPrice lossPrice errorPrice
  rw [back_loss]
  ring

theorem Valid.return_bound (ha : a.Valid p (4*T)) (ht : Timing p T k r) (hw : Window L r n)
    (hs : Disjoint S (a.state 0)) (hs' : Disjoint S (a.state (4*T)))
    (ho : Overlap S r A) (hA : 0 ≤ A) (hv : Bounded v)
    (hm : ∑ i, v i ≤ (S.card:ℝ)/(1-z)) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    functional S (a.pipe 0 (4*T)) z v ≤ a.price S k r n T z A := by
  have h1 := ha.absorb ht hw hs ho hA hv hz
  have h2 := ha.reverse.absorb ht hw (by simpa only [back,tsub_zero] using hs') ho hA hv hz
  unfold charge at h1 h2
  rw [a.reverse,energy_transpose] at h2
  have h3 := mul_le_mul_of_nonneg_left (a.middle T S) hz.1
  have h4 : 2*mode S v ≤ constantPrice L S.card z := by
    unfold mode constantPrice
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Site L)))) (Nat.cast_nonneg (α := ℝ) S.card)
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [price_eq,functional,switch _ v,switch _ v,transpose_transpose]
  linarith

end Track
end Dyson.Core.Pass
