module
public import Dyson.Land.Point

@[expose] public section
noncomputable section
namespace Dyson.Land
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}

attribute [local irreducible] Geometry.ball

def crowd (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :=
  ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else Visit.contact μ 82 i j r

def pairs (B : Finset (Site L)) :=
  ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else Ledger.one (Near i j 82)

theorem crowd_front (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (r : Story L) :
    crowd μ B (c::r) = μ.d*pairs B + crowd μ (send B c) r := by
  have he (F : Site L → ℝ) : ∑ i ∈ send B c, F i = ∑ i ∈ B, F (swap c i) :=
    sum_image (swap c).injective.injOn
  simp only [crowd,pairs,he,Finset.mul_sum,← Finset.sum_add_distrib,Equiv.apply_eq_iff_eq]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases h : i = j <;> simp [h,Visit.contact]

theorem pairs_nn (B : Finset (Site L)) : 0 ≤ pairs B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact le_rfl;exact one_nn _

theorem pair_needed (h : ¬Clear B) : 1 ≤ pairs B := by
  unfold Clear Bridge.Thin at h
  simp only [not_forall, not_not] at h
  obtain ⟨x,S,hS,hB⟩ := h
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have ht : Near i j 82 := Near.trans (Near.symm (show Near x i 41 from hs hi))
    (show Near x j 41 from hs hj)
  let f := fun (i j : Site L) => if i = j then 0 else Ledger.one (Near i j 82)
  have hf (i j : Site L) : 0 ≤ f i j := by unfold f; split;exact le_rfl;exact one_nn _
  have hh := single_le_sum (f:=fun i => ∑ j ∈ B, f i j)
    (fun _ _ => sum_nonneg fun _ _ => hf ..) (hB hi)
  apply le_trans _ (le_trans (single_le_sum (f:=f i) (fun j _ => hf i j) (hB hj)) hh)
  simp [f,hij,Ledger.one,ht]

theorem waste_tick (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    waste μ B [c] ≤ μ.d*Screen.bill c + μ.d*pairs B := by
  have he := mul_nonneg μ.nn (pairs_nn B)
  cases c with
  | some a =>
    simpa [waste,duration,Screen.bill] using
      (show μ.d - useful μ B [some a] ≤ μ.d+μ.d*pairs B by
        linarith only [he,useful_nn μ B [some a]])
  | none =>
    by_cases h : Clear B
    · simpa [waste,useful,duration,Screen.bill,count,seen,h] using he
    simpa [waste,useful,duration,Screen.bill,count,seen,h] using
      mul_le_mul_of_nonneg_left (pair_needed h) μ.nn

theorem waste_crowd (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    waste μ B r ≤ μ.d*Screen.hits r + crowd μ B r := by
  induction r generalizing B with
  | nil => simp [Screen.hits,crowd,Visit.contact]
  | cons c r ih =>
    have hh := waste_join μ B [c] r
    rw [travel_front,travel_nil,List.singleton_append] at hh
    rw [hh,crowd_front,Screen.hits]
    linarith only [waste_tick μ B c,ih (send B c)]

def Separated (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (K : ℝ) :=
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Visit.contact μ 82 i j r ≤ K

theorem Separated.cost (hs : Separated μ B r K) (hk : 0 ≤ K) :
    waste μ B r ≤ μ.d*Screen.hits r + B.card*(B.card*K) := by
  apply (waste_crowd ..).trans
  apply add_le_add_right
  apply le_trans (b:=∑ _ ∈ B, ∑ _ ∈ B, K)
  · exact sum_le_sum fun i hi => sum_le_sum fun j hj => by split;exact hk; exact hs i hi j hj ‹_›
  simp only [sum_const,nsmul_eq_mul,le_refl]

end Dyson.Land
