module
public import Dyson.Core.BoxFlux.Trotter

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open Arch Real

theorem trace_twist (V : Edge L → ℝ) (a : Lift (Site L)) (l : Strip L) (h : ℝ) :
    (trace (field (Site L) h * (twist V a l)ᵀ)).re =
    offset (Site L) h * duet a (Real.exp (-h)) 0 (fun _ D => exp (2*integral V D l)) := by
  rw [trace,marginal,domain,sum_filter,← Equiv.sum_comp (spinSets (Site L)),Finset.mul_sum,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  change _ = _ * if Closed a (down σ) then Real.exp (-h) ^ (down σ).card *
    exp (2*integral V (down σ) l) else 0
  simp only [down_fixed,diag_apply,field,diagonal_mul,transpose_apply,twist,Matrix.of_apply]
  split
  · simp only [offset,← Complex.ofReal_mul,Complex.ofReal_re,← Complex.ofReal_exp]
    simp only [← Real.exp_nat_mul,← Real.exp_add,mag_down]
    congr 1; ring
  simp

def factors (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (h : ℝ) :=
  offset (Site L) h * Revelation.norm (many L hp n).trial (exp (-h))

theorem factors_pos (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (hh : 0 ≤ h) : 0 < factors L hp n h :=
  mul_pos (exp_pos _) (norm_pos _ ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩)

def extract (V : Edge L → ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :=
  fun i D => exp (2*integral V D (tape L hp n i))

theorem zSignal (V : Edge L → ℝ) (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (hh : 0 ≤ h) :
    momentZ V h p n = factors L hp n h *
      Revelation.law (schedule hL hp n) (exp (-h)) (fun i _ D => extract V hp n i D) := by
  have hn := norm_pos (many L hp n).trial
    (show exp (-h) ∈ Set.Icc (0:ℝ) 1 from ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩)
  rw [momentZ,← tilted_grid V hL hp,law_eq,factors,mul_assoc,mul_div_cancel₀ _ hn.ne']
  simp only [tiltedWord,transpose_sum,transpose_smul,Finset.mul_sum,Matrix.mul_smul,trace_sum,
    trace_smul,Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,trace_twist,extract]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem zSignal_zero (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (hh : 0 ≤ h) :
    momentZ (0 : Edge L → ℝ) h p n = factors L hp n h := by
  have he : extract (0 : Edge L → ℝ) hp n = fun _ _ => 1 := by
    ext i D
    simp [extract,Shelter.line]
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  rw [zSignal _ hL hp n hh,he,law_const _ hz,mul_one]

theorem oneSide (hL : 3 ≤ L) (hs : Bracket s k) (hh : 0 ≤ h)
    (hb : Diamagnetic.budget s V ≤ s) :
    ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      Revelation.law (schedule hL hp (slices k j)) (exp (-h))
        (fun i _ D => extract V hp (slices k j) i D) ≤ 2*exp s := by
  filter_upwards [discrete hs h hb] with j hj
  intro hp
  rw [zSignal _ hL hp _ hh,zSignal_zero hL hp _ hh,mul_comm (2*_)] at hj
  exact le_of_mul_le_mul_left hj (factors_pos _ _ _ hh)

end Dyson.Core.BoxFlux
