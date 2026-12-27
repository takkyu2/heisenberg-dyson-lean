module
public import Dyson.Core.Dilute.Scales

/-! The mesh limit is always taken at fixed finite volume. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Finset Filter Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry

variable {L i U : ℕ} [NeZero L] {s z : ℝ}

theorem slices_top (i : ℕ) : Tendsto (slices i) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro U
  exact (Nat.le_mul_of_pos_right U (pow_pos (length_pos i) 2)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

structure Mesh (L : ℕ) [NeZero L] (s : ℝ) (i U : ℕ) : Prop where
  large : 0 < U
  speed : 120*dt s i U ≤ 1
  fine : err L (dt s i U) (slices i U) ≤ fineRate i

theorem mesh_eventually (L : ℕ) [NeZero L] (s : ℝ) (i : ℕ) :
    ∀ᶠ U in atTop, Mesh L s i U := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (slices_top i)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop (120*s)),
    ht.eventually (eventually_ge_atTop (8*(size L)^2*s^2/fineRate i))] with U hu h1 h2
  have hn : 0 < (slices i U:ℝ) := Nat.cast_pos.mpr (slices_pos i hu)
  refine ⟨hu,?_,?_⟩
  · rw [dt,← mul_div_assoc,div_le_iff₀ hn,one_mul]; exact h1
  · have he : 8*(size L)^2*s^2/fineRate i ≤ (slices i U:ℝ) := h2
    rw [div_le_iff₀ (fineRate_pos i)] at he
    rw [err,dt]
    field_simp
    linarith

structure Large (L : ℕ) [NeZero L] (i : ℕ) : Prop where
  wide : Wide L (smallRate i) (testsAt i)
  width : 40*radiusAt i < L

theorem Cold.large (h : Cold i) : ∀ᶠ L : ℕ in atTop, ∀ _ : NeZero L, Large L i := by
  filter_upwards [wide_eventually (smallRate_pos i) h.small
    (show 0 < testsAt i by unfold testsAt; omega),eventually_gt_atTop (40*radiusAt i)]
    with L hw hl hL
  exact ⟨hw hL,hl⟩

theorem Mesh.interval (hm : Mesh L s i U) (hs : Bracket s i) :
    dt s i U ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(hs.time hm.large).pos.le,by linarith [hm.speed]⟩

def edgeOf (L : ℕ) [NeZero L] (i : ℕ) := endPoint L (smallRate i) (testsAt i)
def rateAt (L : ℕ) [NeZero L] (i : ℕ) (z : ℝ) := modeTerm L 1 z + amplitude * fineRate i

theorem rateAt_pos (i : ℕ) (hz : z < 1) : 0 < rateAt L i z :=
  add_pos (by have := sub_pos.mpr hz; unfold modeTerm; positivity)
    (mul_pos amplitude_pos (fineRate_pos i))

theorem edgeOf_lt (L : ℕ) [NeZero L] (i : ℕ) : edgeOf L i < 1 :=
  end_lt _ (smallRate_pos _) (Nat.succ_pos _)

theorem Mesh.test (hm : Mesh L s i U) (hs : Bracket s i) (hc : Cold i)
    (hl : Large L i) (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L i))
    {d : Circuit L} (hd : Built (dt s i U) (slices i U) d)
    (P : Finset (Site L)) :
    d.trial.fully z P ≤ (P.card*rateAt L i z)^P.card := by
  obtain ⟨n,hw⟩ := window_exists (radius_large i) hl.width
  have hr := hc.ready hs hm.large hm.fine hm.speed hw hl.wide
  refine (hr.all hd hz P).trans (pow_le_pow_left₀ ?_ ?_ _)
  · have hz' := sub_pos.mpr (hz.2.trans_lt (edgeOf_lt _ _))
    have := fee_pos
    have := mass_pos
    have := spoil_pos (smallRate i) (testsAt i) (radiusAt i)
    unfold modeTerm localError defect err stray scale
    positivity
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs.error hm.large hm.fine))
      (Nat.cast_nonneg _)

theorem Mesh.sparse (hm : Mesh L s i U) (hs : Bracket s i) (hc : Cold i)
    (hl : Large L i) (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L i))
    {d : Circuit L} (hd : Built (dt s i U) (slices i U) d)
    {P : Finset (Site L)} (hP : P.Nonempty) (hS : Sparse P)
    (h : gap L (smallRate i) * P.card ≤ 1-z) :
    d.trial.fully z P ≤ smallRate i ^ P.card := by
  obtain ⟨n,hw⟩ := window_exists (radius_large i) hl.width
  have hr := hc.ready hs hm.large hm.fine hm.speed hw hl.wide
  exact hr.closed z hz _ (member hd hP hS) h

end Dyson.Core.Dilute
