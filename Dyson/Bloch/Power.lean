module
public import Dyson.Bloch.Lattice
public import Dyson.Thermal.Walk
public import Dyson.Core.ReturnEnergy

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Network
variable {L : ℕ} [NeZero L]

theorem walk_power (n : ℕ) (i j : Site L) :
    (walk L^(n+1)) i j =
      (∑ k, ((walk L^n) (i+unitStep L k) j + (walk L^n) (i-unitStep L k) j))/6 := by
  rw [pow_succ']
  exact walk_apply (fun u => (walk L^n) u j) i

theorem walk_markov (L : ℕ) [NeZero L] : Submarkov (walk L) := by
  refine ⟨walk_nonneg,fun i => ?_⟩
  have he := walk_apply (fun _ : Site L => 1) i
  norm_num [mulVec,dotProduct] at he
  exact he.le

theorem walk_shift (n : ℕ) (i j x : Site L) :
    (walk L^n) (x+i) (x+j) = (walk L^n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [walk_power,walk_power]
    simp only [add_assoc,add_sub_assoc,ih]

theorem Modes.walk (a : Modes L) :
    Bloch.walk L = synth a.F (fun i => 1-strain (a.F i)/6) := by
  have he : synth a.F (fun i => 1-strain (a.F i)/6) =
      (1:RM (Site L)) - (1/6:ℝ) • lap L := by
    have hh : (1:RM (Site L)) = synth a.F (fun _ => 1) := by simp [synth,a.onb.tf]
    rw [hh,a.matrix]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,synth_entry,Finset.mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,lap,smul_smul,show (1/6:ℝ)*6 = 1 by norm_num,one_smul,sub_sub_cancel]

theorem kernel_poisson (t : ℝ) (i j : Site L) :
    HasSum (fun n : ℕ => Clock.poisson 6 t n * (walk L^n) i j) (kernel L t i j) := by
  let a := (modes_exist L).some
  have hh (w : ℝ) :
      HasSum (fun n : ℕ => Clock.poisson 6 t n * (1-w/6)^n) (Real.exp (-t*w)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (6*t*(1-w/6))).mul_left (Real.exp (-(6*t)))
    rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -(6*t)+6*t*(1-w/6) = -t*w by ring] at h
    convert h using 1
    funext n; unfold Clock.poisson; rw [mul_pow (6*t) (1-w/6)]; ring
  rw [a.heat,synth_entry]
  have he := hasSum_sum (s := univ) fun k _ =>
    ((hh (strain (a.F k))).mul_right (a.F k i)).mul_right (a.F k j)
  convert he using 1
  funext n
  rw [a.walk,synth_pow a.onb,synth_entry,Finset.mul_sum]
  simp only [mul_assoc]

theorem kernel_shift (t : ℝ) (i j x : Site L) :
    kernel L t (x+i) (x+j) = kernel L t i j := by
  simp only [← (kernel_poisson t _ _).tsum_eq,walk_shift]

theorem kernel_diag (t : ℝ) (i : Site L) : kernel L t i i = torHeat L t := by
  simpa [torHeat] using kernel_shift t (0:Site L) 0 i

theorem Modes.sum (a : Modes L) (t : ℝ) :
    ∑ i, Real.exp (-t*strain (a.F i)) = (L:ℝ)^3 * torHeat L t := by
  rw [← synth_trace a.onb,← a.heat]
  simp only [trace,diag_apply,kernel_diag,sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow]

end Dyson.Bloch
