module
public import Dyson.Core.Journey.Entries

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open Reach hiding fourth
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}
open Extension (fourth fourth_nn)
variable {D G : Step M → ℝ} {F U : Root M → ℝ}
variable {X Y : ℝ}
open Extension (diff)

theorem measured (e : Step M) (hr : steps e ≤ r) (F : Root M → ℝ) (t : Fin 3) :
    ∑ v ∈ cube 0 r, F (e.1.shift v) * signal t v e = measure t F e := by
  have hh := line_sum M.hL (near_self 0 0) (l:=strip e) (i:=e.1.i)
    (show 0+Reach.length (strip e) e.1.i ≤ r from (zero_add _).le.trans hr)
    t (fun v => F (e.1.shift v))
  rw [measure,hh,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [signal,mul_left_comm]

theorem signal_series (F : Root M → ℝ) (t : Fin 3) :
    HasSum (fun v => entry F v (signal t v))
      (M.pool (fun a => count t a * F a) -
        M.flow (fun e => Islands.displacement t e * F e.1)) := by
  rw [← flux,← Avg.sub]
  apply series (signal t) F _ _ (fun v e h => size_le.mpr (signal_near h))
  intro e r hr
  simp only [diff,sub_mul,sum_sub_distrib,measured e hr]
  have ho := measured e hr (fun _ => 1) t
  rw [measure,line_one] at ho
  simp only [one_mul] at ho
  rw [← Finset.mul_sum,ho,Islands.displacement,mul_comm (F e.1)]
  rfl

theorem signal_eight (M : Model) (t : Fin 3) (v : Point) :
    M.flow (fun e => signal t v e ^ 8) ≤ major M.temp 8 := by
  apply le_trans _ (moments M 8)
  apply M.flow.mono
  intro e
  rw [← Even.pow_abs (by decide : Even 8)]
  exact pow_le_pow_left₀ (abs_nonneg _) (signal_bound ..) _

def cost (s Y : ℝ) := 3 * pref s Y * ∑' v, price v

theorem cost_nn (s Y : ℝ) : 0 ≤ cost s Y :=
  mul_nonneg (mul_nonneg (by norm_num) (pref_nn ..)) (tsum_nonneg price_nn)

theorem Slope.series_le (h : Slope F X) {D : Point → Step M → ℝ}
    (hh : HasSum (fun v => entry F v (D v)) C)
    (hD : ∀ v, M.flow (fun e => D v e^8) ≤ Y)
    (hs : ∀ v e, D v e ≠ 0 → size v ≤ steps e) :
    |C| ≤ cost M.temp Y * X := by
  have he := price_sum.mul_left (3*X*pref M.temp Y)
  have hb (v) : ‖entry F v (D v)‖ ≤ 3*X*pref M.temp Y * price v :=
    Real.norm_eq_abs _ ▸ h.entry_bound (hD v) (hs v)
  rw [← Real.norm_eq_abs,← hh.tsum_eq]
  apply le_trans ((norm_tsum_le_tsum_norm hh.summable.norm).trans
    (hh.summable.norm.tsum_le_tsum hb he))
  rw [tsum_mul_left,cost]
  exact le_of_eq (by ring)

theorem Slope.hop_bound (h : Slope F X) (hD : M.flow (fun e => D e^8) ≤ Y) :
    |M.flow (fun e => Pointed.grad F e * D e)| ≤ cost M.temp Y * X :=
  h.series_le (D:=fun v => onHop v D) (hop_series ..) (onHop_eight hD) onHop_near

theorem Slope.flux_bound (h : Slope F X) (t : Fin 3) :
    |M.pool (fun a => count t a * F a) - M.flow (fun e => Islands.displacement t e * F e.1)| ≤
      cost M.temp (major M.temp 8) * X :=
  h.series_le (signal_series F t) (signal_eight M t) fun _ _ ht => size_le.mpr (signal_near ht)

end Dyson.Core.Journey
