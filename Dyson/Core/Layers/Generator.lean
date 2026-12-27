module
public import Dyson.Core.Layers.Uniform

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate

variable {A D : Op (Site L)}
theorem add_together (A B C D : Op (Site L)) :
    together (A+B) (C+D) = together A C + together B D := by
  simp only [together,map_add]; abel

theorem scale_together (t : ℝ) (A B : Op (Site L)) :
    together (t • A) (t • B) = t • together A B := by
  simp only [← Complex.coe_smul,together,map_smul,smul_add]

theorem sum_together {κ : Type} [Fintype κ] (f g : κ → Op (Site L)) :
    together (∑ i, f i) (∑ i, g i) = ∑ i, together (f i) (g i) := by
  simp [together,map_sum,Finset.sum_add_distrib]

theorem square_lr (A : Op (Site L)) :
    together A A ^ 2 = together (A^2) (A^2) + (2:ℝ) • (A ⊗ₖ A) := by
  simp only [together,map_mul,sq,add_mul,mul_add,two_smul ℝ,
    (commute_lr A A).symm.eq,both]
  abel

theorem potential_sq (g : Noise) (x : Site L) :
    together (potential g x) (potential g x) ^ 2 =
    let A := fieldAt (Squares.axis g.dir) x g.pattern
    Squares.sign g.dir • (together (A^2) (A^2) + (2:ℝ) • (A ⊗ₖ A)) := by
  let A := fieldAt (Squares.axis g.dir) x g.pattern
  have he : together (potential g x) (potential g x) = phase g.dir • together A A := by
    simp [potential,A,together,map_smul,smul_add]
  rw [he,smul_pow,phase_sq,Complex.coe_smul,square_lr]

theorem add_noise (g : Noise) (n : Size) :
    (∑ x : Site n.val, together (potential g x) (potential g x)^2) =
      together (g.term n) (g.term n) + (2:ℝ) • overlap g n := by
  simp only [potential_sq,Noise.term,Pi.smul_apply,quadratic,scale_together,sum_together,
    overlap,← Finset.smul_sum,Finset.sum_add_distrib,smul_add]
  rw [smul_comm (Squares.sign g.dir) (2:ℝ)]

theorem combine_noise (n : Size) (p : ι → Noise)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term) :
    (∑ j, together (kick p n j) (kick p n j) ^ 2) =
      together (reward B W n + loadFactor B • links n)
        (reward B W n + loadFactor B • links n) + interaction p n := by
  have he := congrFun hp n
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply] at he
  rw [Fintype.sum_option,Fintype.sum_prod_type,he,sum_together]
  have hz : together (0:Sys n) 0 = 0 := by simp [together]
  simp only [kick,hz,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,add_noise,interaction,
    Pi.smul_apply,Finset.sum_apply,Finset.sum_add_distrib,← Finset.smul_sum]

open scoped Matrix.Norms.Operator

def full (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (u v : ℂ) :=
  generator (together (drift n s t B) (drift n s t B)) (together (bias n t u) (bias n t v))
    (fun i => together (kick p n i) (kick p n i)) t

theorem identify (n : Size) (s t x y : ℝ)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term) :
    full p n B s t x y = A2 n B W p s t x y := by
  rw [full,generator,combine_noise n p hp,A2,sep_eq]
  simp only [drift,H_eq,bias,Complex.coe_smul,source,add_together,scale_together]
  rw [show base n.val s = s • together (links n) (links n) by
    change together (H n s) (H n s) = _; rw [H_eq,scale_together]]
  module

end Dyson.Core.Layers
