module
public import Dyson.Bloch.Mask

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Reflect Real

variable {B C : Finset (Site L)} {K : RM (Site L)} {p d t u : ℝ} {m : ℕ}

theorem norm_eq (f : Site L → ℝ) : norm2 f = sqSum f := by simp [sqSum,norm2,dotProduct,sq]

theorem component_le {f : Site L → ℝ} (hf : sqSum f = 1) (i) : |f i| ≤ 1 := by
  have h : (f i)^2 ≤ 1 := (single_le_sum (f := fun x => (f x)^2) (fun _ _ =>
    sq_nonneg _) (mem_univ i)).trans_eq hf
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem lin_exp {x y c : ℝ} (hy : y ≤ 0) (hc : 0 ≤ c) (he : y ≤ x+c) :
    exp y ≤ exp x + c := by
  rcases le_total y x with h|h
  · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_right hc)
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr h) (exp_le_one_iff.mpr hy)]

theorem moment_bound {w v : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (he : 2*p*v ≤ 1 - w + 10*d) (m : ℕ) :
    w^m ≤ exp (-(2*m*p*v)) + m*(10*d) := by
  have hh : w ≤ exp (w-1) := by linarith [add_one_le_exp (w-1)]
  apply (pow_le_pow_left₀ hw.1 hh m).trans
  rw [← Real.exp_nat_mul]
  exact lin_exp (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hw.2))
    (by positivity) (by linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)])

theorem gram_ray (K : RM (Site L)) (f : Site L → ℝ) :
    f ⬝ᵥ ((K*Kᵀ) *ᵥ f) = norm2 (Kᵀ *ᵥ f) := by
  rw [← Matrix.mulVec_mulVec,← dot_transport]; rfl

theorem single_moment (hK : Flow B C K) (h : SharpStep p d B K) (hd : 0 ≤ d)
    (hp : p ≤ 1/2) (ht : t = 2*m*p) (hb : Band t u) (n : ℕ) :
    pay m (trim B K) ≤ static B t u n + (L:ℝ)^3 * (m * (10*d)) := by
  let Q := trim B K
  have he : (Q*Qᵀ).IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_transpose]
  obtain ⟨F,w,hF,hw⟩ := real_spectral he
  have hs (i) : norm2 (Qᵀ *ᵥ F i) = w i := by rw [← gram_ray,hw,synth_ray hF]
  have ht' (i) : w i ^ m ≤ exp (-(t * effort B (F i))) + m*(10*d) := by
    rw [ht]
    have hn : norm2 (F i) = 1 := (norm_eq _).trans (hF.unit _)
    have hd' := signed_trim h hp (component_le (f := F i) (hF.unit i))
    dsimp only [Q] at hs
    rw [hn,hs] at hd'
    have hk := (trim_flow hK).transpose.contract (F i)
    rw [hn,hs] at hk
    exact moment_bound ⟨(norm2_pos _).trans_eq (hs i),hk⟩ hd hd' m
  change trace ((Q*Qᵀ)^m) ≤ _
  rw [hw,synth_pow hF,synth_trace hF]
  apply (sum_le_sum fun i _ => ht' i).trans
  rw [sum_add_distrib,sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow]
  exact add_le_add_left (static_bound hb B n hF) _

end Dyson.Bloch
