module
public import Dyson.Core.Arc.Sweep

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open NormedSpace Dyson.Core.Vector
open scoped Matrix.Norms.Operator

theorem pulseM_ordered (n : ℕ) (w : Fin n → Edge L) :
    ordered pulseM n w = liftM (word bond n w) := by
  induction n with
  | zero => simp [ordered,word]
  | succ n ih => rw [ordered,word,liftM_follow,ih]; rfl

theorem sum_extract (k : Fin 3) (s : ℝ) (P : Op (Site L)) :
    HasSum (fun n => wordWeight (Edge L) s n *
      ∑ w : Fin n → Edge L, extract k P (liftM (word bond n w)))
        (extract k P (evolution L s)) := by
  let φ := extract k P
  have he := ((exp_series_hasSum_exp' (𝕂 := ℝ) (s • ∑ e : Edge L, pulseM e)).map
    φ φ.continuous_of_finiteDimensional).mul_left (vacuum (Edge L) s)
  rw [evolution,exp_generator,map_smul,smul_eq_mul]
  convert he using 1 <;> try rfl
  funext n
  simp only [Function.comp_apply,smul_pow,map_smul,smul_eq_mul,power_words,map_sum,pulseM_ordered]
  change _ = vacuum (Edge L) s * (_ * (_ * ∑ w : Fin n → Edge L, extract k P (liftM (word bond n w))))
  unfold wordWeight
  ring

theorem field_extract (L : ℕ) [NeZero L] (hs : 0 ≤ s) (h : ℝ) :
    extract 0 (field (Site L) h) (evolution L s) = fieldZ L s h := by
  have he := fieldZ_z (L := L) 1 s (by simpa) h
  rw [one_mul,zGenerating,seamZ,one_mul,twist,Complex.ofReal_zero,mul_zero,zero_div] at he
  have h₁ := gibbs_clock bond 1 s (field (Site L) h) 0
  rw [one_mul,he] at h₁
  refine (sum_extract 0 _ _).unique ?_
  simpa only [mass_extract,seamTrace_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.re_sum] using Complex.hasSum_re h₁

theorem stress_extract (hs : 0 ≤ s) (P : Op (Site L)) :
    extract 2 P (evolution L s) / ((L:ℝ)^3 * fieldZ L s 0) = stress s P := by
  have he := (rows hs P).sigma (fun n => hasSum_fintype (fun w : Fin n → Edge L => row s P ⟨n,w⟩))
  refine ((sum_extract 2 s P).div_const _).unique ?_
  simpa only [Dyson.Core.Vector.row,prior,run,obs_extract,d,Finset.mul_sum,Finset.sum_div] using! he

theorem transverse (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    (extract 2 (rev (field (Site L) (c/(L:ℝ)^3 : ℝ))) (evolution L s) /
      extract 0 (field (Site L) (c/(L:ℝ)^3 : ℝ)) (evolution L s)) / (L:ℝ)^3 = Ry L 1 s c := by
  have he := fieldZ_y (L:=L) 1 s (by simpa) (c/(L:ℝ)^3)
  rw [one_mul,yGenerating_eq] at he
  have h₁ := stress_extract hs (global (Site L) (xField (c/(L:ℝ)^3 : ℝ)))
  rw [Polar.normalized hs he] at h₁
  have hz := fieldZ_positive (L:=L) hs 0
  have hh := fieldZ_positive (L:=L) hs (c/(L:ℝ)^3)
  rw [field_extract _ hs,Ry,yGenerating_eq,rev,← global_field,global_mul,global_mul,xField_basis]
  field_simp at h₁ ⊢
  linarith

end Dyson.Core.Arc
