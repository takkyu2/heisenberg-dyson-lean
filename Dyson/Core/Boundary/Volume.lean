module
public import Dyson.Core.Boundary.Interior

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {P : ℕ} [NeZero P]

open Dyson.Core.Geometry
variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}

theorem volume_bound (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hG : ∀ u, |G u| ≤ 1) (hL : n+1 ≤ L) (hr : n+1+2*extent w ≤ L) (H : L ≤ P)
    (hl : 2 ∣ L) (hp : 2 ∣ P) :
    ((n+1:ℕ):ℝ)^3 * |expectationAt L s h w G - expectationAt P s h w G| ≤
      9*(L:ℝ)^2 * price s h (Fintype.card ι) := by
  let a := includeBox H
  let y := inside (extent w) hL
  let U := surround a (cut L)
  let c z := sever (cut L) s h (sight w G (y z))
  have hx := cut_bound (local_sight w y.injective hG) hl (cut L) hs hh
  have hy := cut_bound (local_sight w (a.injective.comp y.injective) hG) hp U hs hh
  have he z : sever U s h (sight w G ((a ∘ y) z)) = c z := by
    unfold c
    rw [← (box_slice H).isolate hs]
    exact congrArg (sever U s h) (funext fun u => (sight_compatible w hL hr H z G u).symm)
  simp_rw [sight_eq hs,cut_size] at hx
  simp_rw [sight_eq hs,he] at hy
  have hv : ((U.card:ℕ):ℝ) ≤ 2*(3*L^2:ℝ) := by
    exact_mod_cast (surround_size a (cut L)).trans_eq (by rw [cut_size])
  have hg := add_le_add hx (hy.trans (mul_le_mul_of_nonneg_right hv
      (price_nn hs hh.1 (by positivity))))
  rw [← sum_add_distrib] at hg
  have hz := sum_le_sum (s:=univ) (fun z _ => abs_sub_le (expectationAt L s h w G)
    (c z) (expectationAt P s h w G))
  simp only [sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow] at hz
  apply hz.trans
  simp_rw [abs_sub_comm (expectationAt L s h w G)]
  apply hg.trans_eq
  push_cast;ring

theorem compare_volume (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hG : ∀ u, |G u| ≤ 1) (hn : 2*extent w ≤ n) (hm : n ≤ m) :
    |expectationAt (side n) s h w G - expectationAt (side m) s h w G| ≤
      72 * price s h (Fintype.card ι) / side n := by
  have hb := volume_bound (w:=w) (n:=n+1) hs hh hG (L:=side n) (P:=side m)
    (by unfold side;omega) (by unfold side;omega) (by unfold side;omega) ⟨_,rfl⟩ ⟨_,rfl⟩
  rw [show (((n+1+1:ℕ):ℝ)) = (side n:ℝ)/2 by unfold side;push_cast;ring] at hb
  have hp : (0:ℝ) < side n := by exact_mod_cast NeZero.pos _
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < (side n:ℝ)^2 by positivity)
  linarith only [hb]

def fieldValue (s h : ℝ) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) :=
  limUnder atTop (fun n => expectationAt (side n) s h w G)

theorem field_limit (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) (w : ι → Point × Fin 3)
    (hG : ∀ u, |G u| ≤ 1) :
    Tendsto (fun n => expectationAt (side n) s h w G) atTop (𝓝 (fieldValue s h w G)) := by
  suffices CauchySeq (fun n => expectationAt (side n) s h w G) by
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete this
    rwa [fieldValue,hp.limUnder_eq]
  rw [Metric.cauchySeq_iff]
  intro δ hd
  have ht := (tendsto_const_nhds (x:=72*price s h (Fintype.card ι))).div_atTop side_limit
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hd))
  refine ⟨max N (2*extent w),?_⟩
  intro i hi j hj
  rw [Real.dist_eq]
  rcases le_total i j with he|he
  · exact (compare_volume hs hh hG (by omega) he).trans_lt (hN i (by omega))
  rw [abs_sub_comm]
  exact (compare_volume hs hh hG (by omega) he).trans_lt (hN j (by omega))

theorem field_error (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) (hG : ∀ u, |G u| ≤ 1)
    (hn : 2*extent w ≤ n) :
    |expectationAt (side n) s h w G - fieldValue s h w G| ≤
      72 * price s h (Fintype.card ι) / side n := by
  apply le_of_tendsto (((field_limit hs hh w hG).const_sub (expectationAt (side n) s h w G)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact compare_volume hs hh hG hn hm

end Dyson.Core.Boundary
