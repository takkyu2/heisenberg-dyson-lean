module
public import Mathlib

/-! Elementary half-plane calculus for two wires. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex

def cross (a b : ℂ) := a.im * b.re - a.re * b.im

theorem cross_div (a b : ℂ) : (a/b).im = cross a b / normSq b := by
  rw [div_im,cross,sub_div]

theorem slope {a b : ℂ} (h : ∀ t : ℂ, 0 < t.im → a + b*t ≠ 0) :
    0 ≤ (a/b).im := by
  by_cases hb : b = 0
  · simp [hb]
  by_contra! ht
  refine h (-(a/b)) (by simpa) ?_
  field_simp
  ring

theorem cross_ge {a b : ℂ} (h : ∀ t : ℂ, 0 < t.im → a + b*t ≠ 0) :
    0 ≤ cross a b := by
  by_cases hb : b = 0
  · simp [cross,hb]
  have he := slope h
  rwa [cross_div,le_div_iff₀ (normSq_pos.mpr hb),zero_mul] at he

theorem cross_strict {a b : ℂ} (h : 0 < cross a b) {w : ℂ} (hw : 0 < w.im) :
    a + b*w ≠ 0 := by
  intro he
  have h1 : a = -(b*w) := eq_neg_of_add_eq_zero_left he
  have h2 : cross a b = -(normSq b * w.im) := by
    rw [h1]
    simp only [cross,neg_im,neg_re,mul_im,mul_re,normSq_apply]
    ring
  rw [h2] at h
  exact (not_lt.mpr (neg_nonpos.mpr (mul_nonneg (normSq_nonneg _) hw.le))) h

def form (a b c d v w : ℂ) := a + b*v + (c+d*v)*w

def Good (a b c d : ℂ) := ∀ v w : ℂ, 0 < v.im → 0 < w.im → form a b c d v w ≠ 0

def mix (p : ℝ) (b c : ℂ) := (1-(p:ℂ))*b + p*c

variable {a b c d : ℂ}

theorem Good.flip (h : Good a b c d) : Good a c b d := by
  intro v w hv hw
  rw [show form a c b d v w = form a b c d w v by unfold form; ring]
  exact h _ _ hw hv

theorem Good.cross (h : Good a b c d) {v : ℂ} (hv : 0 < v.im) :
    0 ≤ cross (a+b*v) (c+d*v) := cross_ge fun w hw => h v w hv hw

theorem mix_cross (p : ℝ) (a b c d v : ℂ) :
    cross (a+mix p b c*v) (mix p c b+d*v) =
      (1-p)*cross (a+b*v) (c+d*v) + p*cross (a+c*v) (b+d*v) +
        p*(1-p)*normSq (b-c)*v.im := by
  simp only [cross, mix,add_im,add_re,mul_im,mul_re,sub_im,sub_re,one_re,one_im,
    ofReal_re,ofReal_im,normSq_apply]
  ring

theorem Good.mix (h : Good a b c d) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Good a (mix p b c) (mix p c b) d := by
  rcases hp.1.eq_or_lt with hb|hb
  · simpa [HalfPlane.mix,← hb] using h
  rcases hp.2.eq_or_lt with hc|hc
  · simpa [HalfPlane.mix,hc] using h.flip
  by_cases he : b = c
  · subst c
    simpa only [show HalfPlane.mix p b b = b by unfold HalfPlane.mix; ring] using h
  intro v w hv hw
  apply cross_strict _ hw
  rw [mix_cross]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) (h.cross hv)) (mul_nonneg hb.le (h.flip.cross hv)))
    (mul_pos (mul_pos (mul_pos hb (sub_pos.mpr hc)) (normSq_pos.mpr (sub_ne_zero.mpr he))) hv)

theorem real_rayleigh {a b c d : ℝ} (h : Good a b c d) : a*d ≤ b*c := by
  have he := h.cross (v := I) (by simp)
  simp [cross] at he
  linarith

end Dyson.Core.HalfPlane
