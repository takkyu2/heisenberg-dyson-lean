module
public import Dyson.Core.Pin.Exclude

@[expose] public section
noncomputable section
namespace Dyson.Core.Pin
open Finset Matrix Network Exposure HalfPlane Ports
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {a : Board α} {B S : Finset α} {x y : α} {z : ℝ} {d : Trial α Ω}

def blind (B : Finset α) := arrow (stop B)
def blur (z : ℝ) (U B : Finset α) : M α :=
  diagonal fun i => if i ∈ B then 0 else if i ∈ U then z else 1

omit [Fintype α] in
theorem blind_eq (B : Finset α) :
    blind B = diagonal (fun i => if i ∈ B then (0:ℝ) else 1) := by
  ext i j
  by_cases h : i = j <;> simp [blind,arrow,stop,clear,h,ite_not]

theorem blind_right (A : M α) (B : Finset α) (x y : α) :
    (A*blind B) x y = if y ∈ B then 0 else A x y := by
  rw [blind_eq,mul_diagonal]; split <;> simp

theorem blind_left (A : M α) (B : Finset α) (x y : α) :
    (blind B*A) x y = if x ∈ B then 0 else A x y := by
  rw [blind_eq,diagonal_mul]; split <;> simp

theorem blind_insert (S : Finset α) (i : α) : blind (insert i S) = kill i * blind S := by
  rw [blind_eq,kill,blind_eq,diagonal_mul_diagonal]; congr 1
  funext j; by_cases h : j = i <;> simp [h]

theorem blur_stop (z : ℝ) (B : Finset α) : blur z univ B = z • blind B := by
  rw [blur,blind_eq,← diagonal_smul]; congr 1; ext; simp

theorem blur_step (z : ℝ) {U : Finset α} (hi : x ∉ U) (B : Finset α) :
    blend (1-z) 1 (kill x) * blur z U B = blur z (insert x U) B := by
  rw [blend,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,kill,blur,blur,
    diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,diagonal_apply,smul_eq_mul,mem_insert]
  by_cases h : i = x
  · subst i; split_ifs <;> simp_all
  · simp only [h,false_or,↓reduceIte,one_mul]
    ring

omit [Fintype α] in
theorem blur_mem (z : ℝ) (U : Finset α) (hi : x ∈ B) :
    blur z (insert x U) B = blur z U B := by
  unfold blur; congr 1; funext i
  by_cases h : i = x <;> simp [h,hi]

theorem roll_exclude (z : ℝ) (U B : Finset α) (A : M α) :
    roll z U (fun S => if Disjoint S B then (1-A * blind S * blind B).det else 0) =
      z^(U ∩ B).card * (1-A*blur z U B).det := by
  induction U using Finset.induction_on generalizing A with
  | empty =>
    have hh : blur z ∅ B = blind B := by rw [blur,blind_eq]; simp
    have he : blind (∅ : Finset α) = 1 := by ext; simp [blind_eq,diagonal_apply,Matrix.one_apply]
    simp [roll,draw,hh,he]
  | @insert i U hi ih =>
    rw [roll_insert _ hi,roll_add,roll_scale,roll_scale,ih]
    by_cases hb : i ∈ B
    · have ht : insert i U ∩ B = insert i (U ∩ B) := by ext; simp; grind
      simp [disjoint_insert_left,hb,ht,card_insert_of_notMem (show i ∉ U ∩ B by simp [hi]),
        blur_mem _ _ hb,pow_succ,roll_const]; ring
    · have ht : insert i U ∩ B = U ∩ B := by ext; simp; grind
      simp only [disjoint_insert_left,hb,not_false_eq_true,true_and,blind_insert,← Matrix.mul_assoc,ht]
      rw [ih (A * kill i)]
      have hg := det_gate (kill_linked i) (1-z) 1 (-A) (blur z U B)
      rw [Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_mul,
        Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_assoc A (blend _ _ _),blur_step z hi,
        mul_one,sub_sub_cancel] at hg
      simp only [← sub_eq_add_neg] at hg
      rw [hg]; ring

def remain (B : Finset α) (A : M α) := A * blind B
def coeff (z : ℝ) (a : Board α) (B : Finset α) := mark a B * z^B.card
def part (z : ℝ) (a : Board α) (B : Finset α) :=
  coeff z a B * (1-z • remain B (arrow a)).det

theorem part_eq (z : ℝ) (a : Board α) (B : Finset α) :
    part z a B = roll z univ (fun S =>
      if covered (extra a S) = B then Exposure.colour (extra a S) else 0) := by
  have he := roll_exclude z univ B (arrow a)
  rw [univ_inter,blur_stop,Matrix.mul_smul] at he
  rw [part,coeff,remain,mul_assoc,← he,← roll_scale]
  congr 1
  funext S
  rw [← seal_all,mark_extra,extra,arrow_follow]
  unfold blind; split <;> simp

theorem part_pos (hz : z ∈ Set.Icc (0:ℝ) 1) (a : Board α) (B : Finset α) : 0 ≤ part z a B := by
  rw [part_eq]
  apply sum_nonneg
  intro S _
  refine mul_nonneg (draw_nonneg hz _ _) ?_
  dsimp only
  split
  · exact (factor_pos _ _).le
  exact le_rfl

theorem part_sum (z : ℝ) (a : Board α) (f : Finset α → ℝ) :
    ∑ B, part z a B * f B =
    roll z univ fun S => Exposure.colour (extra a S) * f (covered (extra a S)) := by
  simp only [part_eq,roll,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,ite_mul,zero_mul,Fintype.sum_ite_eq]

end Dyson.Core.Pin
