module
public import Dyson.Core.Watch.Zone

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

attribute [local irreducible] Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
open Real Exposure HalfPlane Ports Pass Pin
variable {A : Site L → Prop} {i : Site L} {R : ℕ}

omit [NeZero L] in
theorem near_pillar (h : Near x y j) (ht : Tall A r y) (hm : j ≤ 3*r) :
    Near x (pillar A r x) j ∧ Tall A r (pillar A r x) := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  have hf : found j (readAt (Tall A r) x) := ⟨v,hv,ht⟩
  have hs := (pick_small hf hm).2
  exact ⟨near_iff.mpr ⟨_,hs.1,rfl⟩,hs.2⟩

theorem connected (h : Scene B l u d k n s b p z)
    (ha : A = Safe B 0 d l u) (hr : j ≤ r) (hj : d ≤ j)
    (ht : Tower A i j r) (hx : Near i x (10*j)) (hy : Near i y (10*j))
    (h₁ : Tall A r x) (h₂ : Tall A r y) (f : Site L → ℝ) :
    |f (imageAt B x)-f (imageAt B y)| ≤
      buffer d j (level s b (carry p B (l++u)) f) i := by
  subst A
  have := h.wide
  obtain ⟨v,hv,he⟩ := lift_in (c:=Geometry.point i)
    (by rwa [proj_point] : Near (proj L (Geometry.point i)) x (10*j))
  obtain ⟨w,hw,hf⟩ := lift_in (c:=Geometry.point i)
    (by rwa [proj_point] : Near (proj L (Geometry.point i)) y (10*j))
  rw [← he] at h₁
  rw [← hf] at h₂
  have h₃ := h₁.at_lift.reduce hr
  have h₄ := h₂.at_lift.reduce hr
  have hs := connect (ht j le_rfl hr) (by omega) h₃ (h₃.long_inside hv (by omega))
    (h₄.long_inside hw (by omega)) (hv.mono (by omega))
  have hu := through h hj hs f
  rw [he,hf] at hu
  rw [buffer,add_mul]
  exact hu.trans (le_add_of_nonneg_right (mul_nonneg zero_le_one
    (mul_nonneg (zero_le_one.trans (tariff_ge _)) (sqrt_nonneg _))))

theorem near_chosen (h : Scene B l u d k n s b p z) (ha : A = Safe B 0 d l u)
    (ht : Tower A x j r) (hj : d ≤ j) (hr : j ≤ r) :
    Near x (chosenSite B A r x) (4*j) ∧ chosenSite B A r x ∉ B := by
  have := h.wide
  obtain ⟨i,hi,hh⟩ := ht.lift (by omega) hr
  obtain ⟨hs,hg⟩ := near_pillar hi hh (by omega)
  have hm : A (pillar A r x) := by
    obtain ⟨u,hu,hv⟩ := hg
    rw [← hu];exact hv.opened
  rw [ha] at hm -- substitute consistently
  have hu := middle h hm
  rw [← ha] at hu
  exact ⟨(hs.trans hu.1).mono (by omega),hu.2⟩

theorem grade (h : Scene B l u d k n s b p z) (ha : A = Safe B 0 d l u)
    (ht : Tower A x j r) (hj : d ≤ j) (hr : j ≤ r) (hR : Tower A y r r) (he : Near x y 1) (f : Site L → ℝ) :
    |f (chosenSite B A r x) - f (chosenSite B A r y)| ≤
      buffer d j (level s b (carry p B (l++u)) f) x := by
  have := h.wide
  obtain ⟨i,hi,hh⟩ := ht.lift (by omega) hr
  obtain ⟨hs,hg⟩ := near_pillar hi hh (by omega)
  by_cases h' : j < r
  · obtain ⟨hn,hh'⟩ := near_pillar (he.symm.trans hi) hh (by omega)
    exact connected h ha hr hj ht (hs.mono (by omega)) ((he.trans hn).mono (by omega)) hg hh' f
  obtain rfl : j=r := by omega
  obtain ⟨v,hv,hv'⟩ := hR.lift (by omega) le_rfl
  obtain ⟨hn,hh'⟩ := near_pillar hv hv' (by omega)
  exact connected h ha hr hj ht (hs.mono (by omega)) ((he.trans hn).mono (by omega)) hg hh' f

end Dyson.Core.Watch
