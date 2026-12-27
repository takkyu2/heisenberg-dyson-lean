module
public import Dyson.Core.Dyadic.Gap

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)

theorem step (hg : Good s M) (hN : N ≤ M.L) (h : Slope F X) (t : Fin 3) :
    |pairing (2*N) t F - pairing N t F| ≤ 3*N * (X * (norm s / scale N)) := by
  have he (i : Site 2) :
      |M.pool (fun a => Extension.diff (offset N i) F a * box N t a)| ≤
       3*N * (X * (norm s / scale N)) := by
    apply (M.pool.abs_le _).trans
    simp only [abs_mul]
    exact (h.bound (offset_near N i) _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hg.four hN _) h.1) (by positivity))
  rw [double_pairing,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),div_le_iff₀ (by norm_num)]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun i _ => he i).trans
  rw [sum_const,nsmul_eq_mul,card_univ,volume]
  push_cast; exact le_of_eq (by ring)

def rest (s X : ℝ) (n : ℕ) := 12*X*norm s*(3/4:ℝ)^n

theorem rest_nn (s : ℝ) (h : 0 ≤ X) (n : ℕ) : 0 ≤ rest s X n := by
  unfold rest;have := norm_nn s;positivity

theorem rest_zero (s X : ℝ) : Tendsto (rest s X) atTop (𝓝 0) := by
  simpa only [mul_zero] using!
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)).const_mul
      (12*X*norm s)

theorem unit_scale (n : ℕ) : ((2^n:ℕ):ℝ) / scale (2^n) ≤ (3/4:ℝ)^n := by
  let N := ((2^n:ℕ):ℝ)
  have hN : 0 < N := by unfold N;positivity
  have he : scale (2^n) = N * √N := by
    change √(N^3) = _
    rw [show N^3=N^2*N by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hN.le]
  change N / scale (2^n) ≤ _
  rw [he,← div_div,div_self hN.ne']
  have hl : (4/3:ℝ)^n ≤ √N := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,mul_comm n 2,pow_mul]
    unfold N;push_cast;exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (one_div_le_one_div_of_le (by positivity) hl).trans_eq
  rw [one_div,← inv_pow];norm_num

theorem chain_one (hg : Good s M) (hN : 2^n ≤ M.L) (h : Slope F X) (t : Fin 3) :
    |pairing (2^(n+1)) t F - pairing (2^n) t F| ≤ rest s X n - rest s X (n+1) := by
  have ht : pairing (2^(n+1)) t F = pairing (2*2^n) t F := by
    have hh {i j : ℕ} [NeZero i] [NeZero j] (h : i=j) : pairing i t F = pairing j t F := by subst j;rfl
    exact hh (pow_succ' ..)
  rw [ht]
  apply (step hg hN h _).trans
  have hp := h.1
  have hu := norm_nn s
  have hh := mul_le_mul_of_nonneg_left (unit_scale n) (by positivity : 0 ≤ 3*X*norm s)
  apply le_trans _ (hh.trans _)
  · exact le_of_eq (by ring)
  unfold rest;rw [pow_succ];exact le_of_eq (by ring)

theorem chain (hg : Good s M) (h : Slope F X) (t : Fin 3) (hn : n ≤ j) (hj : 2^j ≤ M.L) :
    |pairing (2^n) t F - pairing (2^j) t F| ≤ rest s X n - rest s X j := by
  induction j, hn using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hh : 2^j ≤ M.L := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _)).trans hj
    rw [abs_sub_comm]
    exact (abs_sub_le _ (pairing (2^j) t F) _).trans
      ((add_le_add (chain_one hg hh h t) ((abs_sub_comm ..).le.trans (ih hh))).trans_eq (by ring))

end Dyson.Core.Dyadic
