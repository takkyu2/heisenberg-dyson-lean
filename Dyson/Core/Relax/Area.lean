module
public import Dyson.Core.Relax.Nash

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


open Dyson.Core.Geometry
attribute [local irreducible] Geometry.ball
variable [NeZero L] {F E : Site L → ℝ} {x y : Site L}

open Bridge
variable {B : Finset (Site L)} {s p : ℝ} {l₁ l₂ : Strip L} {d j₀ R : ℕ}


def mainK (B : Finset α) (z : ℝ) (K : M α) := z • (blind B*K)

theorem mass_cost (hk : Submarkov K) (ht : Submarkov Kᵀ) (hc : Full K)
    (hf : ∀ i, 0 ≤ f i) {B : Finset α} (hz : z ≤ 1) :
    ∑ i, Bridge.drift K f i ≤ 2 * loss (mainK B z K) f := by
  have he : f ⬝ᵥ (mainK B z K *ᵥ f) ≤ f ⬝ᵥ (K *ᵥ f) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hf i)
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (hf j)
    simp only [mainK,Matrix.smul_apply,smul_eq_mul,blind_left]
    split
    · rw [mul_zero]; exact hk.nonneg i j
    exact mul_le_of_le_one_left (hk.nonneg _ _) hz
  have hh := Submarkov.sum ht (v := fun x => f x ^ 2) (fun x => sq_nonneg _)
  simp only [drift_eq hc,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    mul_sub,mul_assoc,sq] at hh ⊢
  simp only [loss,norm2,dotProduct] at he ⊢
  linarith

def pi (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l₁ l₂ : Strip L) (R : ℕ) (x : Site L) :=
  center B (anchor (Safe B p d l₁ l₂) R x)

def area (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l₁ l₂ : Strip L) (R : ℕ) :=
  univ.image (pi B p d l₁ l₂ R)

def price (s b : ℝ) (d R : ℕ) :=
  (vol (20*R)+1)^2*tariff d^2*vol (24*R)*2/openFloor s b

theorem pi_near (h : Scene B l₁ l₂ d k n s b p z) (hj : d ≤ j₀) (hr : j₀ ≤ R)
    (ht : Tower (Safe B p d l₁ l₂) x j₀ R) :
    Near x (pi B p d l₁ l₂ R x) (4*j₀) ∧ pi B p d l₁ l₂ R x ∉ B := by
  obtain ⟨i,hi,hy⟩ := ht.lift (by have := h.wide; omega) hr
  obtain ⟨hx,v,hv,hh⟩ := anchor_min hy hi
  have hs : Safe B p d l₁ l₂ (anchor (Safe B p d l₁ l₂) R x) := by
    rw [← hv]; exact hh.opened
  obtain ⟨hm,hb⟩ := h.middle hs
  exact ⟨(hx.trans hm).mono (by have := h.wide;omega),hb⟩

theorem area_mass (h : Scene B l₁ l₂ d k n s b p z) (hj : d ≤ j₀) (hr : j₀ ≤ R)
    (ht : ∀ x, Tower (Safe B p d l₁ l₂) x j₀ R) (hf : ∀ i, 0 ≤ F i) :
    ∑ x, smooth B p d l₁ l₂ R F x ≤ vol (4*j₀) * ∑ i ∈ area B p d l₁ l₂ R, F i := by
  let A := gate (area B p d l₁ l₂ R) *ᵥ F
  have ha (i : Site L) : 0 ≤ A i := by simp only [A,gate_mul]; split; exact hf _;exact le_rfl
  rw [← gate_mass (area B p d l₁ l₂ R) F]
  apply le_trans _ (sum_around ha (4*j₀))
  apply sum_le_sum; intro i _
  have he := near_le ha (pi_near h hj hr (ht i)).1
  simpa only [A,gate_mul,area,mem_image_of_mem _ (mem_univ i),↓reduceIte] using! he

def budget (B : Finset (Site L)) (p s b : ℝ) (l₁ l₂ : Strip L) (d R : ℕ)
    (F : Site L → ℝ) (x : Site L) :=
  buffer d R (level s b (carry p B (l₁++l₂)) F) x ^ 2

theorem area_energy (h : Scene B l₁ l₂ d k n s b p z) (hf : ∀ i, 0 ≤ F i) (R : ℕ) :
    ∑ x, budget B p s b l₁ l₂ d R F x ≤
      price s b d R * loss (mainK B z (carry p B (l₁++l₂))) F := by
  let D := carry p B (l₁++l₂)
  have hb := open_pos s h.early.1
  have hh := mass_cost h.flow.forward h.flow.backward (carry_full _ _ _) hf (B:=B) h.field.2.le
  simp only [budget,buffer,mul_pow,Real.sq_sqrt (around_pos (h.positive _) _ _),← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_around (h.positive F) (24*R)) (sq_nonneg (tariff d)))
    (sq_nonneg (vol (20*R)+1))).trans
  simp only [level,← Finset.sum_div]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hb.le) (vol_pos _).le)
      (sq_nonneg _)) (sq_nonneg _))
  exact le_of_eq (by unfold price; ring)

theorem road (h : Scene B l₁ l₂ d k n s b p z) (hr : d ≤ R)
    (ht : ∀ x, Tower (Safe B p d l₁ l₂) x R R) (ha : vol (4*R) ≤ w) (hb : price s b d R ≤ w) :
    Road (mainK B z (carry p B (l₁++l₂))) (area B p d l₁ l₂ R) w := by
  intro v hv
  refine ⟨smooth B p d l₁ l₂ R v,budget B p s b l₁ l₂ d R v,fun _ => hv _,?_,?_,?_,?_⟩
  · intro x y hx
    simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _)
      (h.grade hr le_rfl (ht x) hx v) 2
  · intro t
    exact sum_image_le_of_nonneg (f:=fun x => (v x-t)^2) (fun _ _ => sq_nonneg _)
  · exact (area_mass h hr le_rfl ht hv).trans
      (mul_le_mul_of_nonneg_right ha (sum_nonneg (fun _ _ => hv _)))
  · apply (area_energy h hv R).trans
    have hh := mass_cost h.flow.forward h.flow.backward (carry_full _ _ _) hv (B:=B) h.field.2.le
    have hg := sum_nonneg (s := univ) (fun i _ => drift_pos h.flow.forward v i)
    exact mul_le_mul_of_nonneg_right hb (by linarith)

end Dyson.Core.Relax
