module
public import Dyson.Core.Shelves.Screen
public import Dyson.Core.Exception.Fade

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}

theorem sum_safe (j N : ℕ) :
    ∑ i ∈ Icc j N, safeRate i ≤ 2*safeRate j := by
  let f (i : ℕ) := 2*safeRate i
  have h (i : ℕ) : safeRate i ≤ f i-f (i+1) := by
    have ha : safeRate (i+1) ≤ (1/2)*safeRate i := by
      unfold safeRate
      rw [← pow_succ']
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
        rw [pow_succ];have : 0 < (2:ℕ)^i := by positivity
        omega)
    unfold f;linarith
  by_cases hj : j ≤ N
  · rw [show Icc j N = Ico j (N+1) by ext; simp]
    apply le_trans (sum_le_sum (s:=Ico j (N+1)) fun i _ => h i)
    have hh := sum_range_add_sum_Ico (fun i => f i - f (i+1)) (show j ≤ N+1 by omega)
    rw [sum_range_sub',sum_range_sub'] at hh
    have hp : 0 ≤ f (N+1) := by unfold f safeRate;positivity
    linarith only [hh,hp]
  · simp [Icc_eq_empty_of_lt (not_le.mp hj),safeRate]

theorem safe_top : Tendsto safeRate atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))

theorem roof_top (H : Pointed.Fine s φ) (m : ℕ) :
    Tendsto (roof m) φ atTop :=
  (length_top (by have := block_min m; omega : 0 < blockSize m)).comp H.side

theorem height (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Heights (together hs) (roof m) (posts m k) := by
  have ht := Pointed.joint hs H
  refine ⟨roof_top ht.toFine m,?_⟩
  intro ε he
  obtain ⟨j,hj⟩ := ((safe_top.const_mul 2).eventually_lt_const
    (by linarith : 2*0 < ε/2)).exists
  refine ⟨rangeAt (blockSize m) j,?_,?_⟩
  · have hu : 20*blockSize m ≤ rangeAt (blockSize m) j := Nat.mul_le_mul_left _ (unit_size _ _)
    have := block_min m;omega
  filter_upwards [booked hs hc hw H,Exception.K4 hs hc.1.1 H (half_pos he),
    (index_top.comp ht.toFine.side).eventually (eventually_ge_atTop j)] with M hb hh hm
  have hg := (hb.edge hc hm).trans (sum_safe ..)
  apply lt_of_le_of_lt _ (by linarith : ε/2+2*safeRate j < ε)
  have ha : M.pool (fun a => Exception.rare M m a.B) ≤ ε/2 := by
    rw [atCover M (fun _ => Exception.rare M m)]
    exact hh.1
  apply le_trans _ (add_le_add ha hg)
  rw [← Avg.add]
  apply M.pool.mono
  intro a
  rw [Exception.outside]
  by_cases ht : Arch.thin M.L m a.B
  · rw [ite_eq_left ht,zero_add]
    by_cases hu : Watch.quiet (roof m) (posts m k) (rangeAt (blockSize m) j) M a
    · rw [Ledger.one,ite_eq_right (not_not.mpr hu)]
      exact one_nn _
    · apply le_trans (Ledger.one_le _)
      exact le_of_eq (ite_eq_left ⟨ht,fun t => hu fun r h h' => t r h (by omega)⟩).symm
  · rw [ite_eq_right ht]
    exact (Ledger.one_le _).trans (le_add_of_nonneg_right (one_nn _))

end Dyson.Core.Shelves
