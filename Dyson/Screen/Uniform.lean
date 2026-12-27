module
public import Dyson.Screen.Stage

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

theorem sheet_sub (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    Submarkov (kernel (sheet μ B r)) := by
  constructor
  · intro i j;rw [kernel_apply,sheet,Matrix.of_apply]
    apply Avg.ge
    intro w
    exact (raw_sub _ _).nonneg i j
  intro i
  simp only [kernel_apply,sheet,Matrix.of_apply,← Avg.sum]
  apply Avg.le
  intro w
  exact (raw_sub _ _).total i

theorem inv_bound [Fintype α] [DecidableEq α] {U : M α}
    (hu : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (i j : α) :
    |(1-z • U)⁻¹ i j| ≤ 1/(1-z) := by
  let v (k : α) := (1-z • U)⁻¹ k j
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun k => |v k|) ⟨i,mem_univ _⟩
  have he := congrArg (fun A : M α => A x j) (mul_nonsing_inv _
    (hu.det (z:=z) (by rw [abs_of_nonneg hz.1];exact hz.2)))
  simp only [Matrix.sub_mul,one_mul,Matrix.smul_mul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul] at he
  change v x - z*(U *ᵥ v) x = (1 : M α) x j at he
  have hb := abs_add_le ((1 : M α) x j) (z*(U *ᵥ v) x)
  rw [← sub_eq_iff_eq_add.mp he,abs_mul,abs_of_nonneg hz.1] at hb
  have h₁ : |(1 : M α) x j| ≤ 1 := by rw [Matrix.one_apply];split <;> norm_num
  have h₂ := mul_le_mul_of_nonneg_left
    (hu.abs_mulVec v x (abs_nonneg _) (fun k => hx k (mem_univ _))) hz.1
  refine le_trans (hx i (mem_univ _)) ((le_div_iff₀ (sub_pos.mpr hz.2)).mpr ?_)
  linarith

variable {T : α → ℝ} {U : α → Aug (Site L)}

theorem Modest.potentialAt (h : ∀ i j, Modest T (fun a => U a i j))
    (hu : ∀ a, Submarkov (kernel (U a))) (hz : z ∈ Set.Ico (0:ℝ) 1) (i : Site L) :
    Modest T (fun a => potential z (U a) i) := by
  simp only [Arc.potential,disc,mulVec,dotProduct]
  exact sum _ _ fun j => (of_bound (fun a => inv_bound (hu a) hz i j)).mul (h _ _)

theorem Modest.gainAt (h : ∀ i j, Modest T (fun a => U a i j))
    (hu : ∀ a, Submarkov (kernel (U a))) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Modest T (fun a => gain z (U a)) := by
  simp only [gain,work,rear,dotProduct]
  exact (const _).mul ((h _ _).add ((const _).mul (sum _ _ fun j =>
    (h _ _).mul (potentialAt h hu hz j))))

theorem Modest.next {g : α → ℝ} (h : Modest (fun a => |T a|+1) g) : Modest T g := by
  obtain ⟨K,hK,he⟩ := h
  refine ⟨2*K,by positivity,fun a => (he a).trans (exp_le_exp.mpr ?_)⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ |T a|+1)]
  nlinarith [mul_nonneg hK (abs_nonneg (T a))]

theorem Stage.gainAt (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Modest Stage.time (fun a : Stage L => gain z (sheet a.p a.S a.path)) := by
  apply Modest.next
  apply Modest.gainAt _ (fun a => sheet_sub ..) hz
  apply Modest.sheetAt
  intro a
  rw [abs_of_nonneg (by positivity : 0 ≤ |a.time|+1),abs_of_nonneg a.nn]
  exact a.path_le

end Dyson.Screen
