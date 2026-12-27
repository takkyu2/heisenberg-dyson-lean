module
public import Dyson.Bloch.Surcharge

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Ports Exposure HalfPlane Sweeps Sweeps.Circuit Dilute Filter
attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

variable {i N U k r n m T : ℕ} {s p z δ : ℝ} {a : Circuit L}

def cutoff (i : ℕ) := (2^i:ℕ)^20
def spanAt (i : ℕ) := (2^i:ℕ)^14
def manyAt (i : ℕ) := 71*i+1
def densityCoeff := 1 + Dilute.amplitude
def common (i : ℕ) := densityCoeff * fineRate i
def sparseRate (i : ℕ) := Geometry.allowance (overlapAt i) * common i

theorem cutoff_pos (i : ℕ) : 0 < cutoff i := by unfold cutoff; positivity
theorem cutoff_eq (i : ℕ) : (cutoff i:ℝ) = dyad i ^ 20 := by simp [cutoff,dyad]
theorem span_eq (i : ℕ) : (spanAt i:ℝ) = dyad i ^ 14 := by simp [spanAt,dyad]
theorem densityCoeff_pos : 0 < densityCoeff := add_pos one_pos amplitude_pos
theorem common_pos (i : ℕ) : 0 < common i := mul_pos densityCoeff_pos (fineRate_pos _)
theorem sparseRate_pos (i : ℕ) : 0 < sparseRate i :=
  mul_pos (zero_lt_one.trans_le (allowance_one _)) (common_pos _)

structure Room (L : ℕ) [NeZero L] (i : ℕ) (z : ℝ) : Prop where
  large : Large L i
  wide : Wide L (smallRate i) (manyAt i)
  edge : z ≤ edgeOf L i
  endPt : z ≤ endPoint L (smallRate i) (manyAt i)
  mode : gap L (fineRate i) * (↑(12*L:ℕ):ℝ) ≤ 1-z
  span : 40 * spanAt i < L

theorem room_eventually (hc : Cold i) (hz : z < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ _ : NeZero L, Room L i z := by
  have hf := fineRate_pos i
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hf).const_mul_atTop
    (sub_pos.mpr hz)
  filter_upwards [hc.large,wide_eventually (smallRate_pos i) hc.small
    (show 0 < manyAt i by unfold manyAt; omega),end_eventually (smallRate_pos i) hz (testsAt i),
    end_eventually (smallRate_pos i) hz (manyAt i),ht.eventually (eventually_ge_atTop 768),
    eventually_gt_atTop (40*spanAt i)] with L hl hw he hp hh hd hL
  refine ⟨hl hL,hw hL,he hL,hp hL,?_,hd⟩
  rw [gap,div_mul_eq_mul_div,div_le_iff₀ (by positivity),volume]
  push_cast
  have hm : 768 ≤ (1-z)*(fineRate i * L) := hh
  have hv : (L:ℝ) ≤ (L:ℝ)^2 := le_self_pow₀ (by exact_mod_cast NeZero.pos L) (by decide)
  have := mul_le_mul_of_nonneg_left hv (show 0 ≤ (1-z)*fineRate i*L by
    have := sub_pos.mpr hz; positivity)
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) L)]

theorem Room.heat (hl : Room L i z) (hz : z < 1) (h : k ≤ 12*L) :
    modeTerm L k z ≤ fineRate i := by
  have he := fineRate_pos i
  have hh := mode_le he hz ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
    (gap_pos L he).le).trans hl.mode)
  linarith

theorem Room.single (hl : Room L i z) (hm : Mesh L s i U)
    (hs : Bracket s i) (hc : Cold i) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (ha : Built (dt s i U) (slices i U) a) (x : Site L) :
    a.trial.fully z {x} ≤ common i := by
  have he := hm.test hs hc hl.large ⟨hz.1,hl.edge⟩ ha {x}
  rw [card_singleton,Nat.cast_one,one_mul,pow_one,rateAt] at he
  rw [common,densityCoeff,add_mul,one_mul]
  exact he.trans (add_le_add_left (hl.heat hz.2 (by have := NeZero.pos L; omega)) _)

theorem Room.sparse (hl : Room L i z) (hm : Mesh L s i U)
    (hs : Bracket s i) (hc : Cold i) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (ha : Built (dt s i U) (slices i U) a) (P : Finset (Site L)) (hP : P.Nonempty)
    (hd : Sparse P) : a.trial.fully z P ≤ sparseRate i ^ P.card := by
  obtain ⟨j,hw⟩ := window_exists (radius_large i) hl.large.width
  have hr := hc.ready hs hm.large hm.fine hm.speed hw hl.large.wide
  have hi := hr.wide.risk hr.window hr.walls ⟨hz.1,hl.edge⟩ (N := slices i U) (p := dt s i U)
    (fun y hy => hr.closed y ⟨hy.1,hy.2.trans hl.edge⟩)
  have ht := allowance_one (overlapAt i)
  have hh := zero_le_one.trans ht
  have he := ha.estimate hm.speed hz hr.time hr.window hP (Sparse_overlap hd hr.overlap)
    hh (spoil_pos _ _ _).le hi
  have h1 := spoil_pos (smallRate i) (testsAt i) (radiusAt i)
  have h2 := Pass.fee_pos
  have h3 := Pass.mass_pos
  have h4 := sub_pos.mpr hz.2
  refine he.trans (pow_le_pow_left₀ ?_ ?_ _)
  · unfold modeTerm defect err stray scale
    positivity
  · rw [sparseRate,common,densityCoeff,add_mul,one_mul,mul_add]
    refine add_le_add ((hl.heat hz.2 hd.card).trans
      (le_mul_of_one_le_left (fineRate_pos _).le ht)) ?_
    refine (defect_scale ht (by unfold err; positivity) (by unfold stray scale; positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (hs.error hm.large hm.fine) hh

end Dyson.Bloch
