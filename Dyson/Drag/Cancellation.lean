module
public import Dyson.Drag.Sheet

@[expose] public section
noncomputable section
namespace Dyson.Drag
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}

theorem pulse_eq (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    pulse μ B c i = ∑ a, (rate μ B c a-μ.d)*increment (some a) i := by
  have hh : μ.atom (fun e => increment e i) = 0 := Calm.centered μ i (coord 0)
  have hn : increment (none : Tick L) i = 0 := by simp [increment,inc_none,axial]
  rw [pulse,Channel.charge μ B c (fun e => increment e i),hn,zero_add]
  rw [Mesh.expand,hn,zero_add] at hh
  simp only [sub_zero] at hh ⊢
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,hh,sub_zero]

theorem edge_pair (a : Edge L) (f : Site L → ℝ) :
    ∑ i, f i*increment (some a) i = (f a.1-f (tip a))*axial (aim a.2) := by
  have he (i) : f i*increment (some a) i = (if i=a.1 then f i*axial (aim a.2) else 0) -
      (if i=tip a then f i*axial (aim a.2) else 0) := by
    simp only [increment,axial,inc,Prod.fst_sub,Int.cast_sub]
    split_ifs <;> simp
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sub_mul]

theorem against (μ : Mesh L) (B : Finset (Site L)) (c : Tick L)
    (f : Site L → ℝ) :
    ∑ i, f i * pulse μ B c i = ∑ a, (rate μ B c a-μ.d) *
    ((f a.1-f (tip a))*axial (aim a.2)) := by
  simp only [pulse_eq,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  rw [← edge_pair,Finset.mul_sum]
  apply sum_congr rfl;intro i _;ring

theorem ax_unit (j : Fin 3) : |axial (aim j)| ≤ 1 := by
  fin_cases j <;> norm_num [axial,aim,e₁,e₂,e₃]

theorem pulse_lip (μ : Mesh L) (B : Finset (Site L)) (c : Tick L)
    (h : Grain.Lip f C) (hc : 0 ≤ C) :
    |∑ i, f i * pulse μ B c i| ≤ Flood.base μ B c * C := by
  rw [against]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (base_bound ..) hc)
  rw [Finset.sum_mul]
  apply sum_le_sum;intro a _
  have hh := h a.1 (aim a.2) (aim_mem _).1
  rw [aim_on,abs_sub_comm] at hh
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (ax_unit _)).trans hh)
    (abs_nonneg _)

theorem balance (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (f : Site L → ℝ) :
    (∑ i, f i * wind μ B [c] i) + (∑ i ∈ B, f i*increment c i) = ∑ i, f i*pulse μ B c i := by
  have ht (i : Site L) (hi : i ∈ B) : f i * increment c i = f i*pulse μ B c i := by
    rw [pulse_tag μ hi]
  rw [sum_congr rfl ht]
  have he : (∑ i, if i ∈ B then f i*pulse μ B c i else 0) =
      ∑ i ∈ B, f i*pulse μ B c i := by rw [sum_ite_mem,univ_inter]
  rw [← he,← sum_add_distrib]
  apply sum_congr rfl;intro i _
  rw [wind_one];split <;> simp

theorem error (h : Regular μ B r K) (hi : i ∉ B) (c : Tick L) :
    |(course μ B r *ᵥ wind μ (travel B r) [c]) i -
      (P μ r.length *ᵥ wind μ (travel B r) [c]) i| ≤
    Channel.precision K/(1+duration μ r)^2 * (2*Flood.base μ (travel B r) c) := by
  simp only [mulVec,dotProduct,← sum_sub_distrib,← sub_mul]
  apply (abs_sum_le_sum_abs ..).trans
  have he := Channel.precision_nn h.nn
  apply le_trans _ (mul_le_mul_of_nonneg_left (Channel.source_mass ..)
    (div_nonneg he (sq_nonneg _)))
  rw [Finset.mul_sum]
  apply sum_le_sum;intro j _
  rw [abs_mul]
  by_cases hh : j ∈ travel B r
  · rw [blocked μ hh,abs_zero,mul_zero]
    exact mul_nonneg (div_nonneg he (sq_nonneg _)) (Channel.source_nn ..)
  exact mul_le_mul (Channel.pointwise h hi hh) (wind_bound ..)
    (abs_nonneg _) (div_nonneg he (sq_nonneg _))

def shift (K : ℝ) := 2*Channel.precision K+Grain.constant K

theorem shift_nn (hk : 0 ≤ K) : 0 ≤ shift K := add_nonneg
  (mul_nonneg (by norm_num) (Channel.precision_nn hk)) (Grain.constant_pos hk).le

theorem step_cost (h : Regular μ B r K) (hi : i ∉ B) (c : Tick L) :
    |(course μ B r *ᵥ wind μ (travel B r) [c]) i +
      ∑ x ∈ travel B r, P μ r.length i x * increment c x| ≤
    shift K * (Flood.base μ (travel B r) c / (1+duration μ r)^2) := by
  let y := (P μ r.length *ᵥ wind μ (travel B r) [c]) i
  have he := balance μ (travel B r) c (P μ r.length i)
  change y+_ = _ at he
  have hx := pulse_lip μ (travel B r) c (Grain.derivative h i)
    (Grain.grade_pos h.nn (duration_nn ..)).le
  rw [← he] at hx
  have ht := (abs_add_le ..).trans (add_le_add (error h hi c) hx)
  change |_ - y + (y+_)| ≤ _ at ht
  rw [← add_assoc,sub_add_cancel] at ht
  apply ht.trans_eq
  unfold shift Grain.grade;ring

end Dyson.Drag
