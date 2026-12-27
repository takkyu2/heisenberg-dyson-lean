module
public import Dyson.Bloch.Diagonal
public import Dyson.Bloch.Mode

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open NormedSpace

variable {L : ℕ} [NeZero L]

def walk (L : ℕ) [NeZero L] : RM (Site L) := Matrix.of fun i j =>
  (∑ k : Fin 3, ((if j = i + unitStep L k then (1:ℝ) else 0) +
    (if j = i - unitStep L k then (1:ℝ) else 0))) / 6

def lap (L : ℕ) [NeZero L] := (6:ℝ) • (1 - walk L)
def kernel (L : ℕ) [NeZero L] (t : ℝ) := exp ((-t) • lap L)
def torHeat (L : ℕ) [NeZero L] (t : ℝ) := kernel L t 0 0

theorem walk_nonneg (i j : Site L) : 0 ≤ walk L i j := by
  unfold walk; rw [of_apply]
  exact div_nonneg (sum_nonneg fun _ _ =>
    add_nonneg (by split <;> norm_num) (by split <;> norm_num)) (by norm_num)

theorem walk_apply (v : Site L → ℝ) (i : Site L) :
    (walk L *ᵥ v) i = (∑ k, (v (i+unitStep L k)+v (i-unitStep L k)))/6 := by
  simp only [mulVec,dotProduct,walk,of_apply,div_mul_eq_mul_div,← Finset.sum_div,
    Finset.sum_mul]
  rw [sum_comm]
  simp [add_mul,Finset.sum_add_distrib]

theorem walk_symm (i j : Site L) : walk L i j = walk L j i := by
  have hp (k) : j = i + unitStep L k ↔ i = j - unitStep L k := by
    rw [eq_sub_iff_add_eq,eq_comm]
  have hm (k) : j = i - unitStep L k ↔ i = j + unitStep L k := by
    rw [eq_sub_iff_add_eq,eq_comm]
  rw [walk,of_apply,of_apply]
  congr 1
  exact sum_congr rfl fun i _ => by simp only [hp,hm]; rw [add_comm]

theorem lap_symm (L : ℕ) [NeZero L] : (lap L).IsHermitian := by
  have hw : (walk L)ᵀ = walk L := by ext i j; exact walk_symm j i
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,lap,transpose_smul,
    transpose_sub,hw,transpose_one]

theorem lap_quad (v : Site L → ℝ) : v ⬝ᵥ (lap L *ᵥ v) = strain v := by
  have he (k : Fin 3) :
      ∑ i, (2*(v i)^2 - v i * (v (i+unitStep L k)+v (i-unitStep L k))) =
        ∑ i, (v i-v (i+unitStep L k))^2 := by
    have h0 := Equiv.sum_comp (Equiv.addRight (unitStep L k)) (fun i => v i ^ 2)
    have h1 := Equiv.sum_comp (Equiv.addRight (unitStep L k)) (fun i => v i * v (i-unitStep L k))
    simp only [Equiv.coe_addRight,add_sub_cancel_right] at h0 h1
    simp only [sub_sq,mul_add,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,h0]
    rw [← h1]
    simp only [show ∀ i, v (i + unitStep L k) * v i = v i * v (i+unitStep L k) from
      fun i => mul_comm _ _,mul_assoc]
    ring_nf
    simp only [add_comm (unitStep L k),← Finset.sum_mul]
    ring
  rw [lap,smul_mulVec,sub_mulVec,one_mulVec,dotProduct_smul,strain,Fintype.sum_prod_type]
  simp only [dotProduct,Pi.sub_apply,walk_apply,smul_eq_mul,tip]
  rw [sum_comm (f := fun i k => (v i-v (i+unitStep L k))^2)]
  simp_rw [← he]
  rw [sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    push_cast
    ring

structure Modes (L : ℕ) [NeZero L] where
  F : RM (Site L)
  onb : Ortho F
  matrix : lap L = synth F (fun i => strain (F i))

theorem modes_exist (L : ℕ) [NeZero L] : Nonempty (Modes L) := by
  obtain ⟨F,d,hF,he⟩ := real_spectral (lap_symm L)
  have hd (i) : strain (F i) = d i := by rw [← lap_quad,he,synth_ray hF]
  exact ⟨⟨F,hF,by simpa only [hd] using he⟩⟩

theorem Modes.heat (a : Modes L) (t : ℝ) :
    kernel L t = synth a.F (fun i => Real.exp (-t*strain (a.F i))) := by
  rw [kernel,a.matrix,synth_scale,synth_exp a.onb]

end Dyson.Bloch
