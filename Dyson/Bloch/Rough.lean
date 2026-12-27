module
public import Dyson.Bloch.Near

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

variable {B : Finset (Site L)} {f g v : Site L → ℝ}

def slope (f : Site L → ℝ) (e : Edge L) := f e.1 - f (tip e)
def raised (B : Finset (Site L)) (f : Site L → ℝ) := f ∘ fill B

def missing (B : Finset (Site L)) :=
  univ.filter fun e : Edge L => ¬(e.1 ∉ B ∧ tip e ∉ B)
def removed (B : Finset (Site L)) (f : Site L → ℝ) :=
  ∑ e ∈ missing B, slope f e ^ 2

def shell (B : Finset (Site L)) (g : Site L → ℝ) :=
  ∑ e ∈ missing B, 2 * vol 200 * area 200 (Geometry.density B g) e.1

def fault (B : Finset (Site L)) (n : ℕ) (f : Site L → ℝ) :=
  ∑ e : Edge L, bad B e.1 200 n * slope (raised B f) e ^ 2

theorem split_energy (B : Finset (Site L)) (f : Site L → ℝ) :
    strain f = dirichlet B f + removed B f := by
  rw [strain,dirichlet,removed,missing,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by unfold edgeEnergy slope; split_ifs <;> simp_all

theorem open_raise (B : Finset (Site L)) (f : Site L → ℝ) :
    dirichlet B (raised B f) = dirichlet B f := by
  apply sum_congr rfl
  intro e _
  unfold edgeEnergy
  split
  next h => simp [raised,fill_self h.1,fill_self h.2]
  rfl

theorem edge_split (B : Finset (Site L)) (f g : Site L → ℝ) (e : Edge L) :
    edgeEnergy B f e ≤ 2 * edgeEnergy B (f-g) e + 2 * edgeEnergy B g e := by
  unfold edgeEnergy; split
  · simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (f e.1 - f (tip e) - 2*(g e.1 - g (tip e)))]
  simp

theorem density_split (B : Finset (Site L)) (f g : Site L → ℝ) (i : Site L) :
    Geometry.density B f i ≤
      2 * Geometry.density B (f-g) i + 2 * Geometry.density B g i := by
  unfold Geometry.density
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  split_ifs <;> linarith [edge_split B f g e]

theorem raised_edge (B : Finset (Site L)) (f g : Site L → ℝ) (e : Edge L) (n : ℕ) :
    slope (raised B f) e ^ 2 ≤
      2 * vol 200 * area 200 (Geometry.density B (raised B f - g)) e.1 +
      2 * vol 200 * area 200 (Geometry.density B g) e.1 +
      bad B e.1 200 n * slope (raised B f) e ^ 2 := by
  have h (v : Site L → ℝ) : 0 ≤ 2 * vol 200 * area 200 (Geometry.density B v) e.1 :=
    mul_nonneg (mul_nonneg two_pos.le (vol_pos _).le) (area_pos (density_pos _ _) _ _)
  unfold bad; split
  next hg =>
    rw [zero_mul,add_zero]
    have ht := fill_path hg (raised B f)
    have hi (x : Site L) : fill B (fill B x) = fill B x := by
      unfold fill
      split_ifs with h1 h2
      all_goals first | rfl | (exfalso; exact (Classical.choose_spec h2).2 (by assumption))
    simp only [raised,Function.comp_apply,hi] at ht
    apply ht.trans
    have hu := area_mono 200 e.1 (density_split B (raised B f) g)
    rw [area_add,area_scale,area_scale] at hu
    exact (mul_le_mul_of_nonneg_left hu (vol_pos _).le).trans_eq (by ring)
  next =>
    rw [one_mul]
    exact le_add_of_nonneg_left (add_nonneg (h _) (h _))

theorem sum_first (g : Site L → ℝ) :
    ∑ e : Edge L, g e.1 = 3 * ∑ i, g i := by
  simp [Fintype.sum_prod_type,Finset.mul_sum]

theorem sum_tip (g : Site L → ℝ) :
    ∑ e : Edge L, g (tip e) = 3 * ∑ i, g i := by
  simp only [Fintype.sum_prod_type,tip]
  rw [sum_comm]
  have ht (k) : ∑ i, g (i+unitStep L k) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight _) g
  simp [ht]

def reroute := 12 * vol 200 ^ 2

theorem reroute_ge : 1 ≤ reroute := by norm_num [reroute,vol]

theorem removed_bound (B : Finset (Site L)) (n : ℕ) (f g : Site L → ℝ) :
    removed B (raised B f) ≤ reroute * dirichlet B (raised B f - g) +
      shell B g + fault B n f := by
  apply (sum_le_sum (s := missing B) fun e _ => raised_edge B f g e n).trans
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add ?_ le_rfl)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      mul_nonneg (bad_pos _ _ _ _) (sq_nonneg _)))
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    mul_nonneg (mul_nonneg two_pos.le (vol_pos _).le) (area_pos (density_pos _ _) _ _))).trans_eq
  rw [← Finset.mul_sum,sum_first,area_sum,sum_density,reroute]; ring

end Dyson.Bloch
