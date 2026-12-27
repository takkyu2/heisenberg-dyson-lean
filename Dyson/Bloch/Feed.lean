module
public import Dyson.Bloch.Spread

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network

variable {B C : Finset (Site L)} {W U : M (Site L)} {w f : Site L → ℝ}
variable {s p z : ℝ} {k n N t : ℕ} {v : Track L}

theorem packet_flow (hw : Packet B w) (hu : Flow B C U) : Packet C (Uᵀ *ᵥ w) where
  pos := hu.transpose.pos hw.pos
  mass := (hu.transpose.mass hw.pos).trans hw.mass
  open_at j he := by
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨hg,hf⟩ := mul_ne_zero_iff.mp hi
    exact mt (hu.across i j hg).mpr (hw.open_at _ hf)

def feeder (s z : ℝ) (k : ℕ) (w : Site L → ℝ) :=
  2 * (1/(1-z)) / Fintype.card (Site L) + 4*traceCoeff/(s*k) +
    localTax*k^2/s * norm2 w

def share (v : Track L) (w : Site L → ℝ) (k n t : ℕ) :=
  badShare (v.state t) ((v.pipe 0 t)ᵀ *ᵥ w) k n

theorem feed (h : v.Valid p N) (hk : Window L k n) (hs : 0 < s)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hw : Packet (v.state 0) w) (hf : Bounded f)
    (hm : ∑ i, f i ≤ 1/(1-z)) (ht : t ≤ N) :
    z*(w ⬝ᵥ (v.pipe 0 N *ᵥ f)) ≤ feeder s z k w + share v w k n t +
      z*(s*v.testCost N f t/8) := by
  have hu := packet_flow hw (h.prefix ht)
  have he := spread_sum hu (h.pull_test ht hf) hk hs
  have hg := (h.pull_mass ht hf).trans hm
  have hh := (h.prefix ht).transpose.contract w
  rw [dot_transport,Track.pull,Matrix.mulVec_mulVec,← v.cut ht] at he
  have hv := traceCoeff_pos
  have hc := localTax_pos
  have hr := norm2_pos w
  have hy := badShare_pos (v.state t) hu.pos k n
  have hz' := sub_pos.mpr hz.2
  have hl : 0 ≤ feeder s z k w + share v w k n t :=
    add_nonneg (by unfold feeder; positivity) hy
  have ha : w ⬝ᵥ (v.pipe 0 N *ᵥ f) ≤
      feeder s z k w + share v w k n t + s*v.testCost N f t/8 := by
    apply he.trans
    unfold feeder share Track.testCost
    unfold Track.pull at *
    gcongr
  apply (mul_le_mul_of_nonneg_left ha hz.1).trans
  rw [mul_add]
  exact add_le_add_left (mul_le_of_le_one_left hl hz.2.le) _

theorem feed_period (h : v.Valid p N) (hk : Window L k n) (hp : 0 < p) (hn : 0 < N)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hw : Packet (v.state 0) w) (hf : Bounded f)
    (hm : ∑ i, f i ≤ 1/(1-z)) :
    z*(w ⬝ᵥ (v.pipe 0 N *ᵥ f)) ≤ feeder (N*p) z k w +
      (∑ i ∈ range N, share v w k n (i+1))/N +
      (2*energy (v.pipe 0 N) z f + v.loss N)/8 := by
  have he := sum_le_sum (s := range N) fun i hi =>
    feed h hk (show 0 < (N:ℝ)*p by positivity) hz hw hf hm (Nat.succ_le_of_lt (mem_range.mp hi))
  have hh := h.budget hp.le hf ⟨hz.1,hz.2.le⟩ (t := 0) (n := N) (by omega)
  simp only [zero_add] at hh
  simp only [Finset.sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_div] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [mul_add,mul_add,mul_div_cancel₀ _ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)]

theorem hs_rows (W : M (Site L)) : ∑ x, norm2 (W x) = trace (W*Wᵀ) := by
  simp [norm2,dotProduct,Matrix.trace,Matrix.mul_apply]

def weather (v : Track L) (N k n : ℕ) :=
  (∑ i ∈ range N, damage (v.state (i+1)) k n)/N

def fee (v : Track L) (N k n : ℕ) (s z X : ℝ) :=
  2*(1/(1-z)) + (L:ℝ)^3*(4*traceCoeff/(s*k)) + localTax*k^2/s * X +
    weather v N k n + (L:ℝ)^3*v.loss N/8

theorem share_sum (h : v.Valid p N) (ht : t ≤ N)
    (hw : Submarkov Wᵀ) (k n : ℕ) :
    ∑ x, share v (W x) k n t ≤ damage (v.state t) k n := by
  have hh : Submarkov (W * v.pipe 0 t)ᵀ := by
    rw [transpose_mul]
    exact (h.prefix ht).backward.mul hw
  simpa only [share,row_product] using badShare_sum (v.state t) hh k n

theorem feeder_sum (W : M (Site L)) (s z : ℝ) (k : ℕ) :
    ∑ i, feeder s z k (W i) =
    2*(1/(1-z)) + (L:ℝ)^3*(4*traceCoeff/(s*k)) + localTax*k^2/s * trace (W*Wᵀ) := by
  simp only [feeder,Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,hs_rows,volume,Nat.cast_pow]
  have hl := NeZero.pos L
  rw [mul_div_cancel₀ _ (by positivity : (L:ℝ)^3 ≠ 0)]

theorem feed_total (h : v.Valid p N) (hk : Window L k n) (hp : 0 < p) (hn : 0 < N)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hw : ∀ x, Packet (v.state 0) (W x)) (ht : Submarkov Wᵀ)
    (F : Site L → Site L → ℝ) (hf : ∀ x, Bounded (F x))
    (hm : ∀ x, ∑ i, F x i ≤ 1/(1-z)) :
    ∑ x, z*((W * v.pipe 0 N) *ᵥ F x) x ≤ fee v N k n (N*p) z (trace (W*Wᵀ)) +
      (∑ x, energy (v.pipe 0 N) z (F x))/4 := by
  have he := sum_le_sum (s := univ) fun x _ => feed_period h hk hp hn hz (hw x) (hf x) (hm x)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,sum_const,card_univ,nsmul_eq_mul,
    volume,Nat.cast_pow,feeder_sum,← Finset.mul_sum] at he
  rw [sum_comm (s := univ) (t := range N)] at he
  simp only [← Matrix.mulVec_mulVec,← Finset.mul_sum]
  apply he.trans
  have hu := div_le_div_of_nonneg_right (sum_le_sum (s := range N) fun i hi =>
    share_sum h (Nat.succ_le_of_lt (mem_range.mp hi)) ht k n) (Nat.cast_nonneg (α := ℝ) N)
  unfold fee weather
  linarith only [hu]

end Dyson.Bloch
