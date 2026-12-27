module
public import Dyson.Core.Pass.Source

/-! Aggregating the local energies at many test points. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network Real

variable {L r n : ℕ} [NeZero L] {S : Finset (Site L)} {B : Finset (Site L)}
variable {A : ℝ} {f : Site L → ℝ}

def localRoot (B : Finset (Site L)) (f : Site L → ℝ) (r : ℕ) (x : Site L) :=
  work (density B f ∘ proj L) r (Dyson.Core.Geometry.point x)

def layers (B : Finset (Site L)) (f : Site L → ℝ) (r n : ℕ) (x : Site L) :=
  budget (density B f ∘ proj L) (Dyson.Core.Geometry.point x) r n

def energyCoeff := 2 * vol 41

theorem energyCoeff_pos : 0 < energyCoeff := mul_pos (by norm_num) (vol_pos _)

theorem Overlap.scale (h : Overlap S r A) (hw : Window L r n) (B : Finset (Site L))
    (f : Site L → ℝ) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ S, localRoot B f (radius r j) i ^ 2 ≤
      energyCoeff * A * dirichlet B f * Dyson.Core.Geometry.multiplicity j := by
  have ht := (radius_mono hj r).trans hw.bound
  have hs := periodic_overlap (b := 40) (r := 20*radius r j) (by omega)
    (density_pos B f) S (h j)
  rw [sum_density] at hs
  simp only [localRoot,work,sq_sqrt (localSum_nonneg
    (f := density B f ∘ proj L) (fun _ => density_pos _ _ _) _ _)]
  exact hs.trans_eq (by unfold energyCoeff; ring)

theorem Overlap.local (h : Overlap S r A) (hw : Window L r n) (B : Finset (Site L))
    (f : Site L → ℝ) :
    ∑ i ∈ S, localRoot B f r i ^ 2 ≤ energyCoeff * A * dirichlet B f := by
  simpa only [radius_zero,Dyson.Core.Geometry.multiplicity,show 0/64=0 by decide,pow_zero,
    mul_one] using h.scale hw B f (Nat.zero_le n)

theorem Overlap.sum_layers (h : Overlap S r A) (ha : 0 ≤ A) (hw : Window L r n) (B : Finset (Site L))
    (f : Site L → ℝ) :
    ∑ i ∈ S, layers B f r n i ≤
      276 * (vol 200 / √r) * √(S.card * (energyCoeff * A * dirichlet B f)) :=
  sum_budget S (fun _ => density B f ∘ proj L) Dyson.Core.Geometry.point r n
    (mul_nonneg (mul_nonneg energyCoeff_pos.le ha) (dirichlet_pos B f))
    (fun _ hj => h.scale hw B f hj)

def traceCoeff := 276^2 * vol 200 ^ 2 * energyCoeff

theorem traceCoeff_pos : 0 < traceCoeff := by
  unfold traceCoeff; have := energyCoeff_pos; have := vol_pos 200; positivity

theorem Overlap.layer_sq (h : Overlap S r A) (ha : 0 ≤ A) (hw : Window L r n)
    (B : Finset (Site L)) (f : Site L → ℝ) :
    (∑ i ∈ S, layers B f r n i)^2 ≤
      traceCoeff * A * dirichlet B f * (S.card / (r:ℝ)) := by
  have hn := mul_nonneg (mul_nonneg energyCoeff_pos.le ha) (dirichlet_pos B f)
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => budget_nonneg _ _ _ _) (h.sum_layers ha hw B f) 2).trans_eq
  rw [mul_pow,mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg _),
    sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hn)]
  unfold traceCoeff; ring

end Dyson.Core.Pass
