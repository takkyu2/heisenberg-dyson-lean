module
public import Dyson.Bloch.Compare

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

def coeff (a : Modes L) (f : Site L → ℝ) (k : Site L) :=
  ∑ i, a.F k i * f i

def rate (a : Modes L) (k : Site L) := strain (a.F k)

def polish (a : Modes L) (m f : Site L → ℝ) (i : Site L) :=
  ∑ k, m k * coeff a f k * a.F k i

theorem coeff_polish (a : Modes L) (m f : Site L → ℝ) (k : Site L) :
    coeff a (polish a m f) k = m k * coeff a f k := by
  rw [coeff]
  unfold polish
  conv_lhs => simp only [Finset.mul_sum]
  rw [sum_comm]
  have he (j) : ∑ i, a.F k i * (m j * coeff a f j * a.F j i) =
      m j * coeff a f j * (if k = j then 1 else 0) := by
    rw [← a.onb.rows,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he]
  simp

theorem coeff_sub (a : Modes L) (f g : Site L → ℝ) (k : Site L) :
    coeff a (f-g) k = coeff a f k - coeff a g k := by
  simp [coeff,mul_sub,sum_sub_distrib]

theorem fft_strain (a : Modes L) (f : Site L → ℝ) :
    strain f = ∑ k, rate a k * coeff a f k ^ 2 := by
  rw [← lap_quad,a.matrix,synth_quad]; rfl

def cut (a : Modes L) (t u : ℝ) (k : Site L) : ℝ :=
  if t * rate a k ≤ u then 1 else 0

def smooth (a : Modes L) (t u : ℝ) (f : Site L → ℝ) := polish a (cut a t u) f
def adjusted (a : Modes L) (t u : ℝ) (k : Site L) :=
  if t * rate a k ≤ u then rate a k else chargeRate * rate a k

theorem band_split (a : Modes L) (t u : ℝ) (f : Site L → ℝ) :
    strain f = strain (smooth a t u f) + strain (f-smooth a t u f) := by
  rw [fft_strain a f,fft_strain a (smooth a t u f),fft_strain a (f-_),← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_sub,smooth,coeff_polish,cut]
  split <;> simp

theorem band_charge (a : Modes L) (t u : ℝ) (f : Site L → ℝ) :
    ∑ k, adjusted a t u k * coeff a f k ^ 2 =
      strain (smooth a t u f) + chargeRate * strain (f-smooth a t u f) := by
  rw [fft_strain a (smooth a t u f),fft_strain a (f-_),Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_sub,smooth,coeff_polish,cut,adjusted]
  split <;> simp [mul_assoc]

theorem band_le (a : Modes L) (t u : ℝ) (B : Finset (Site L)) (n : ℕ) (f : Site L → ℝ) :
    ∑ k, adjusted a t u k * coeff a (raised B f) k ^ 2 ≤
      dirichlet B f + toll B n f (smooth a t u (raised B f)) := by
  rw [band_charge]
  exact compare_energy _ _ _ _ (band_split ..)

def sqSum {α : Type} [Fintype α] (f : α → ℝ) := ∑ i, f i ^ 2
def blocked (B : Finset (Site L)) (f : Site L → ℝ) := ∑ i ∈ B, f i ^ 2
def effort (B : Finset (Site L)) (f : Site L → ℝ) := dirichlet B f + blocked B f

theorem effort_pos (B : Finset (Site L)) (f : Site L → ℝ) : 0 ≤ effort B f :=
  add_nonneg (dirichlet_pos _ _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem full_norm (a : Modes L) (B : Finset (Site L)) (f : Site L → ℝ) :
    sqSum f ≤ (∑ k, coeff a (raised B f) k ^ 2) + blocked B f := by
  simp only [coeff,a.onb.parseval,blocked]
  rw [show B = univ.filter (fun i => i ∈ B) by ext; simp]
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  next h => simp [raised,fill_self h]

end Dyson.Bloch
