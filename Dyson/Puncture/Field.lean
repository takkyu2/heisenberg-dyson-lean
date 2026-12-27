module
public import Dyson.Puncture.Clock

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator

theorem law_weight (D : Finset (Site L)) (s z : ℝ) (f : Board (Site L) → ℝ) :
    weight (law D s) z f = ∑ m, softWeight z (lawPerm D s) ∅ m * f m := by
  simp only [Dilute.weight,law,roll,powerset_univ,Fintype.sum_prod_type,softWeight,
    extra_form,move,Exposure.colour,empty_union,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem law_total (D : Finset (Site L)) (s z : ℝ) :
    total (law D s) z = softTotal z (lawPerm D s) ∅ := by
  simp only [Dilute.total,law_weight,mul_one,softTotal]

theorem law_marked (D : Finset (Site L)) (s z : ℝ) (P : Finset (Site L)) :
    marked (law D s) z P = softProb z (lawPerm D s) ∅ (AllBlocked ∅ P) := by
  rw [marked,Dilute.average,law_total,law_weight,softProb,softEvent]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  have he : P ⊆ Exposure.covered m ↔ AllBlocked ∅ P m := by
    simp only [Exposure.covered,captured,AllBlocked,Finset.subset_iff,mem_filter,mem_univ,true_and]
  simp [he,mul_ite]

def Z (D : Finset (Site L)) (s h : ℝ) (P : Finset (Site L)) :=
  softTotal (Real.exp (-h)) (lawPerm D s) P

theorem pos (D : Finset (Site L)) (hs : 0 ≤ s) {h : ℝ} (hh : 0 ≤ h) (P : Finset (Site L)) :
    0 < Z D s h P := by
  have ht := valid_clock Prod.fst (finish D) hs
  refine lt_of_lt_of_le ?_ (soft_total (ht.nonneg 1) ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩ P)
  rw [ht.total]; exact zero_lt_one

theorem insertion (hd : D.card ≤ 2) (hs : 0 ≤ s) {h : ℝ} (hh : 0 ≤ h) :
    Z D s h ∅ ≤ 4*Z D s h D := by
  have ht := valid_clock Prod.fst (finish D) hs
  have hz : Real.exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  refine le_trans (b := 2^D.card * Z D s h D) ?_
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd).trans
      (by norm_num)) (pos _ hs hh _).le)
  rw [Z,Z,softTotal,softTotal,Finset.mul_sum]
  exact sum_le_sum fun m _ => by simpa only [empty_union] using! soft_loss (ht.nonneg 1) hz ∅ D m

theorem Span.loss (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) {h : ℝ} (hh : 0 ≤ h) (hz : Real.exp (-h) ≤ topZ L i)
    {x : Site L} (hx : x ∉ D) :
    2*(Z D s h ∅ - Z D s h {x}) ≤ tight i * Z D s h ∅ := by
  have hv : Real.exp (-h) ∈ Set.Icc (0:ℝ) (topZ L i) := ⟨(Real.exp_pos _).le,hz⟩
  have he := (limit D hs (full_duration s i)).fully
    ⟨hv.1,hz.trans (topZ_lt _ _).le⟩ {x}
  have ha : marked (law D s) (Real.exp (-h)) {x} ≤ tight i := by
    apply le_of_tendsto he
    filter_upwards [mesh_eventually L s i] with u hu
    exact w.one hd hc hs hu (grid_runs _ (hu.interval hs) _) hv hx
  rw [law_marked,softProb,show AllBlocked ∅ {x} = fun m => Blocked m.2 (∅ ∪ m.1) x by
    funext m; simp [AllBlocked],blocked_difference] at ha
  exact (div_le_iff₀ (pos D hs.pos.le hh _)).mp ha

end Dyson.Puncture
