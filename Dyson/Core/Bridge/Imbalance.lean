module
public import Dyson.Core.Bridge.Cells

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}
open Dilute Filter Topology
variable {m U R : ℕ}
variable {P : Finset (Finset (Site L))} {g E : Site L → ℝ}


def masked (B : Finset (Site L)) (f : Site L → ℝ) (x : Site L) :=
  if x ∈ B then 0 else f x

def imbalance (P : Finset (Finset (Site L))) (f : Site L → ℝ) (B : Finset (Site L)) :=
  ∑ D ∈ P, |∑ x ∈ D, masked B f x|

omit [NeZero L] in
theorem cell_loss {u l : Site L → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (hb : ∀ x ∈ B, u x = 0)
    (hu : ∀ x ∉ B, |u x - g x| ≤ l x) (hl : ∀ x, 0 ≤ l x) (D : Finset (Site L)) :
    ∑ x ∈ D, f x * u x ≤ ∑ x ∈ D, l x + (∑ x ∈ D, |g x-cellMean D g|) +
      |∑ x ∈ D, masked B f x| := by
  let c := cellMean D g
  have h (x) : f x * u x ≤ l x + |g x-c| + masked B f x * c := by
    by_cases hx : x ∈ B
    · simp only [hb x hx,mul_zero,masked,ite_eq_left hx,zero_mul,add_zero]
      exact add_nonneg (hl x) (abs_nonneg _)
    rw [masked,ite_eq_right hx,← sub_le_iff_le_add,← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans
      ((abs_sub_le _ (g x) _).trans (add_le_add (hu x hx) le_rfl))
  apply (sum_le_sum (fun x (_ : x ∈ D) => h x)).trans
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_mul]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (mean_bound D hg)

theorem valAt_zero (a : Trial (Site L) Ω) (z : ℝ) (f : Site L → ℝ)
    (i : Ω) (B : Finset (Site L)) (x) (hx : x ∈ B) : valAt a z f i B x = 0 := by
  simp [valAt,profile,res,← Matrix.mulVec_mulVec,blind_eq,mulVec_diagonal,hx]

theorem Run.local_compare (h : Run a₀ t w d k n s b p z ρ τ)
    (hP : Cells R P) (hR : 0 < R) (hr : 20*d ≤ r)
    (hf : ∀ x, |f x| ≤ 1) (i : Ω) (B : Finset (Site L)) (hi : active a₀ i B) :
    (1-z)*quad f (green a₀ z i B) ≤ (∑ x, loss a₀ t w d n r s b p z f i B x) +
      70000*R*(∑ x, cost a₀ t w d n r s b p z τ f i B x) + imbalance P f B := by
  let u := valAt a₀ z f i B
  let g := proxy a₀ t w p z d r f i B
  have he : (1-z)*quad f (green a₀ z i B) = ∑ x, f x * u x := by
    simp only [quad,Finset.mul_sum,u,valAt,profile,green,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [he,← hP.split]
  refine (sum_le_sum (fun D (_ : D ∈ P) => cell_loss hf (h.proxy_abs hf hi r)
    (valAt_zero _ _ _ i B) (fun x hx => h.distance hr hf hi hx) (h.loss_pos f r hi) D)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,hP.split]
  exact add_le_add (add_le_add le_rfl (hP.osc hR (h.cost_pos f r hi)
    (fun _ _ hxy => h.grade hr hf hi hxy))) le_rfl

end Dyson.Core.Bridge
