module
public import Dyson.Core.Symmetric.Gates

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]
open Boxes
variable [DecidableEq ι] {p : Site L → ι} {R : ℕ} {G : Op (Site L)}
variable {J : Finset ι} {d u : ι → ℝ} {A : ι → Op α} {F : Op α}

def cap (p : Site L → ι) (k : ℕ) (J : Finset ι) (d : ι → ℝ) (r : ℝ) :=
  gates J d (boxes p k) * sphere (Site L) r

theorem cap_star (p : Site L → ι) (k : ℕ) (J : Finset ι) (d : ι → ℝ) (r : ℝ) :
    (cap p k J d r).IsHermitian := by
  change star _ = _
  rw [cap,star_mul,gates_star (A := boxes p k) J d (fun i => Q_h (cell p i) k) (boxes_disjoint p k),
    show star (sphere (Site L) r) = sphere (Site L) r from proj_star _ _]
  exact ((gates_inv (A := boxes p k) J d (fun i => Q_invariant (cell p i) k)).sphere r).symm.eq

theorem cap_inv (p : Site L → ι) (k : ℕ) (J : Finset ι) (d : ι → ℝ) (r : ℝ) :
    invariant (cap p k J d r) :=
  (gates_inv (A := boxes p k) J d (fun i => Q_invariant (cell p i) k)).mul (sphere_inv _ r)

theorem cap_comm (p : Site L → ι) (k : ℕ) (J : Finset ι) (d : ι → ℝ) (r : ℝ) (i : ι) :
    Commute (boxes p k i) (cap p k J d r) :=
  (commute_gates J d (boxes_disjoint p k i)).mul_right ((Q_invariant (cell p i) k).sphere r)

theorem joint_cap (p : Site L → ι) (k : ℕ) (J : Finset ι) (d : ι → ℝ) (r t : ℝ)
    (ht : t ≠ 0) (hg : Part G) (hv : invariant G) (hc : ∀ i, Commute G (boxes p k i))
    (he : G * cap p k J d r = (t:ℂ) • G) :
    ∃ (B : Op (Site L)) (u : ι → ℝ), Part B ∧ invariant B ∧ sphere (Site L) r * B = B ∧
      (∀ i, B*boxes p k i = (u i:ℂ) • B) ∧ t = ∏ i, scalar J d u i := by
  have hs : sphere (Site L) r * G = G := by
    rw [← (hv.sphere _).eq]
    apply smul_right_injective _ (show (t:ℂ) ≠ 0 by exact_mod_cast ht)
    dsimp only
    rw [← Matrix.smul_mul,← he,cap,mul_assoc,mul_assoc,show sphere (Site L) r *
      sphere (Site L) r = sphere (Site L) r from proj_idem _ _,← mul_assoc]
  obtain ⟨B,u,hb,hw,hg',_,hu⟩ := refine_part (X := boxes p k) hg hv
    (fun i => Q_h _ _) (fun i => Q_invariant _ _) (boxes_disjoint p k)
    hc univ
  have hr : sphere (Site L) r * B = B := by
    rw [← (hw.sphere _).eq,← hg',mul_assoc,(hv.sphere _).eq,hs]
  have hu' := fun i => hu i (mem_univ _)
  refine ⟨B,u,hb,hw,hr,hu',?_⟩
  have he' := congrArg (fun X => B * X) he
  simp only [← mul_assoc,hg',Matrix.mul_smul] at he'
  have ht' := avg_eigen hb.pos he'
  rw [cap,← ((gates_inv (A := boxes p k) J d (fun i => Q_invariant (cell p i) k)).sphere r).symm.eq] at ht'
  rw [← ht']
  apply avg_eigen hb.pos
  rw [← mul_assoc,(hw.sphere _).eq,hr,gates_eigen J d hu']

def attenuation (L k : ℕ) (a r : ℝ) :=
  Real.exp (-(a*(L:ℝ)^3 * (1/2 + radius r/(L:ℝ)^3)^k))

theorem contract (hp : Frame R p) (ha : 0 ≤ a) (hd : ∀ i, d i = a * count p i)
    (hl : ∀ i, d i ≤ 1/2) (J : Finset ι) (k : ℕ) (r : ℝ) (σ : Spin (Site L)) :
    |(cap_star p k J d r).eigenvalues σ| ≤ (∏ i ∈ J, 2*d i) * attenuation L k a r := by
  have hh (i) : 0 ≤ d i ∧ d i ≤ 1/2 := ⟨by rw [hd]; unfold count; positivity,hl i⟩
  let H := cap_star p k J d r
  have hn := prod_nonneg (s := J) (f := fun i => 2*d i) fun i _ =>
    mul_nonneg (by norm_num) (hh i).1
  by_cases ht : H.eigenvalues σ = 0
  · change |H.eigenvalues σ| ≤ _
    rw [ht,abs_zero]
    exact mul_nonneg hn (Real.exp_pos _).le
  obtain ⟨B,u,hb,hv,hr,hu,he⟩ := joint_cap p k J d r _ ht (proj_part H σ)
    ((cap_inv p k J d r).proj H _) (fun i => (proj_commute H (cap_comm p k J d r i) _).symm)
    (proj_eigen H _)
  obtain ⟨hl',hu'⟩ := floor_bound hp hb hv hr hu
  change |H.eigenvalues σ| ≤ _
  rw [he]
  refine (scalar_bound J hh hu').trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) hn)
  simp only [hd,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hl' ha

end Dyson.Core.Symmetric
