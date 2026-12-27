module
public import Dyson.Cuts.Weight
public import Dyson.Flood.Gradient

@[expose] public section
noncomputable section
namespace Dyson.Channel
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
open Dyson.Cuts (Regular cuts slope tally jumps)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}

theorem course_eval (μ : Mesh L) (B : Finset (Site L)) (r : Story L)
    (i : Site L) (f : Site L → ℝ) :
    ∑ j, course μ B r i j * f j =
    μ.run r.length (fun w => f (dest (update B r w) i)) := by
  simp only [course,Matrix.of_apply,← Avg.mul,← Avg.sum]
  simp [Flat.one_zero]

theorem course_sum (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    ∑ j, course μ B r i j = 1 := by simpa using course_eval μ B r i (fun _ => 1)

theorem column_sum (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (j : Site L) :
    ∑ i, course μ B r i j = 1 := by
  simpa only [backwards,transpose_apply] using course_sum μ (travel B r) r.reverse j

theorem course_pos (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i j : Site L) :
    0 ≤ course μ B r i j := (course_sub ..).nonneg i j

def source (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :=
  ∑ a, |rate μ B c a-μ.d| * ends a i

theorem source_nn (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    0 ≤ source μ B c i := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (ends_nn ..)

theorem source_mass (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    ∑ i, source μ B c i ≤ 2*Flood.base μ B c := by
  unfold source
  rw [sum_comm]
  have he (a : Edge L) : ∑ i, ends a i = 2 := by norm_num [ends,Flat.one_zero,sum_add_distrib]
  simp only [← Finset.mul_sum,he]
  rw [← Finset.sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (base_bound ..) (by norm_num)

theorem source_at (h : Regular μ B r K) (hi : i ∉ B) (c : Tick L) :
    (course μ B r *ᵥ source μ (travel B r) c) i ≤
      2*price K * (Flood.base μ (travel B r) c * shape (duration μ r)) := by
  have hx := price_pos h.nn
  have hy := shape_pos (duration_nn μ r)
  apply le_trans (b:=∑ j, (price K * shape (duration μ r))*source μ (travel B r) c j)
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.upper hi j) (source_nn ..)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (source_mass ..) (mul_nonneg hx.le hy.le)).trans_eq (by ring)

def consume (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :=
  cuts r fun a c _ => (course μ B a *ᵥ source μ (travel B a) c) i

theorem consume_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    0 ≤ consume μ B r i := Cuts.nonneg fun _ _ _ _ =>
  sum_nonneg fun _ _ => mul_nonneg (course_pos ..) (source_nn ..)

def allowance (K : ℝ) := 1+14*price K*K

theorem allowance_ge (h : 0 ≤ K) : 1 ≤ allowance K :=
  le_add_of_nonneg_right (by have := price_pos h;positivity)

theorem consume_bound (h : Regular μ B r K) (hi : i ∉ B) :
    consume μ B r i ≤ allowance K := by
  have hh := price_pos h.nn
  apply le_trans (b:=2*price K*cuts r (fun a c _ =>
    Flood.base μ (travel B a) c * shape (duration μ a)))
  · rw [← Cuts.scale];apply Cuts.mono
    intro a c b he
    rw [he] at h
    exact source_at h.left hi c
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left h.shape_charge (show 0 ≤ 2*price K by positivity)]

theorem consume_front (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) (i : Site L) :
    consume μ B (c::r) i = source μ B c i + (gate μ B c *ᵥ consume μ (send B c) r) i := by
  rw [consume,cuts,travel_nil,Flood.empty,one_mulVec]
  simp only [front,travel_front,← mulVec_mulVec]
  congr 1
  simp only [mulVec,dotProduct,consume,← Cuts.scale,← Cuts.sum_over]

theorem free_eq (μ : Mesh L) (r : Story L) : course μ ∅ r = P μ r.length := by
  induction r with
  | nil => rw [Flood.empty,List.length_nil,P_zero]
  | cons c r ih =>
    rw [front,empty_gate,show send ∅ c = ∅ by simp [send],ih,P_mul,List.length_cons,Nat.add_comm]

attribute [local irreducible] Geometry.ball

theorem free_upper (h : Regular μ B r K) (x y : Site L) :
    P μ r.length x y ≤ price K * shape (duration μ r) := by
  have he (r : Story L) : waste μ ∅ r = 0 := by
    have hb : Clear (∅ : Finset (Site L)) := by
      intro i
      rintro ⟨s,hs,hu⟩
      have hc := (mem_powersetCard.mp hs).2
      rw [Finset.subset_empty.mp hu] at hc;contradiction
    have hf (c : Tick L) : seen ∅ c = none := by cases c <;> simp [seen,Free]
    induction r with
    | nil => simp
    | cons c r ih =>
      rw [show c::r = [c]++r from rfl,waste_join,show travel ∅ [c] = ∅ by simp [travel],ih]
      simp [waste,duration,useful,Land.count,hb,hf]
  rw [← free_eq μ r]
  exact Land.upper h.slow h.large (by simp : x ∉ (∅:Finset _)) ((he r).le.trans h.nn) y

end Dyson.Channel
