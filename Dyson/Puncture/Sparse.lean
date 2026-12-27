module
public import Dyson.Puncture.Crowd

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {a b z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

def topZ (L : ℕ) [NeZero L] (i : ℕ) := endPoint L (tight i) (length i)
theorem topZ_lt (L : ℕ) [NeZero L] (i : ℕ) : topZ L i < 1 :=
  end_lt _ (tight_pos i) (by unfold length; omega)

theorem Span.risk (w : Span L i) (hd : D.card ≤ 2) (hc : Cold i)
    (hw : Window L (radiusAt i) n) (hz : z ∈ Set.Icc (0:ℝ) (topZ L i))
    (h : ∀ y ∈ Set.Icc (0:ℝ) z, covered D N p (tight i) y) :
    Threat D N p z (radiusAt i) n (spoil (smallRate i) (testsAt i) (radiusAt i)) := by
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (topZ_lt _ _).le⟩
  intro d hr x
  have hf := (checks hd w.wide hr hz' h).failure hz' hc.walls hw.width hw.enough w.wide.cap
    (Geometry.point x) (radiusAt i)
  have hh : (1/2:ℝ)^(length i) ≤ (1/2:ℝ)^(testsAt i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold length testsAt; omega)
  have he := hf.trans (add_le_add ((w.dense hd hr hz' hz.2 (h z ⟨hz.1,le_rfl⟩)).trans hh) le_rfl)
  refine le_trans ?_ he
  apply d.trial.statistic_mono hz'
  intro B
  by_cases hg : Good (Geometry.point x) (radiusAt i) n (B ∪ D) <;> simp [bad,hg]

structure Deep (i : ℕ) : Prop extends Cold i where
  boost : 96 * Dilute.amplitude ≤ dyad i ^ 2

theorem deep_eventually : ∀ᶠ i in atTop, Deep i := by
  filter_upwards [cold_eventually,dyad_top.eventually (eventually_ge_atTop (96*Dilute.amplitude))]
    with i hc ht
  exact ⟨hc,ht.trans (le_self_pow₀ (dyad_ge _) (by decide))⟩

theorem Deep.improve (hc : Deep i) (h : Bracket s i) (hu : 0 < U)
    (he : err L (dt s i U) (slices i U) ≤ fineRate i) :
    localError L (testsAt i) (lengthAt i) (radiusAt i) (quarter i U)
      (dt s i U) (smallRate i) (allowance (overlapAt i)) ≤ tight i/4 := by
  have hs : 0 ≤ stray (dt s i U) (4*quarter i U) (radiusAt i) +
      spoil (smallRate i) (testsAt i) (radiusAt i) := by
    have := spoil_pos (smallRate i) (testsAt i) (radiusAt i)
    unfold stray scale; positivity
  have ha := allowance_one (overlapAt i)
  refine (defect_scale ha (by unfold err; positivity) hs).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.error hu he) (zero_le_one.trans ha)).trans ?_
  refine (mul_le_mul_of_nonneg_right (base_allowance i)
    (mul_nonneg amplitude_pos.le (fineRate_pos i).le)).trans ?_
  have hi := dyad_pos i
  rw [fineRate,tight]
  field_simp
  linarith [hc.boost]

theorem Span.closed (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) (hm : Mesh L s i U) :
    ∀ z ∈ Set.Icc (0:ℝ) (topZ L i), covered D (slices i U) (dt s i U) (tight i) z := by
  refine continuation w.wide.range (topZ_lt _ _).le ?_
  intro z hz ih q hq hgap
  obtain ⟨d,hr,P,hP,hS,hD,rfl⟩ := hq
  obtain ⟨n,hw⟩ := window_exists (radius_large i) w.width
  have hz' : z ∈ Set.Ico (0:ℝ) 1 := ⟨hz.1,hz.2.trans_lt (topZ_lt _ _)⟩
  have hR := w.risk hd hc.toCold hw hz ih
  have hA := zero_le_one.trans (allowance_one (overlapAt i))
  have he := hr.estimate hm.speed hz' (hs.time hm.large) hw hP hD
    (Sparse_overlap hS (base_overlap i)) hA (spoil_pos _ _ _).le hR
  change d.trial.fully z P ≤ (tight i/2)^P.card
  change d.trial.fully z P ≤ (modeTerm L P.card z +
    localError L (testsAt i) (lengthAt i) (radiusAt i) (quarter i U)
      (dt s i U) (smallRate i) (allowance (overlapAt i)))^P.card at he
  refine he.trans (pow_le_pow_left₀ ?_ ?_ _)
  · have := fee_pos
    have := mass_pos
    have := spoil_pos (smallRate i) (testsAt i) (radiusAt i)
    have := sub_pos.mpr hz'.2
    unfold modeTerm localError defect err stray scale
    positivity
  · have hu := mode_le (K := P.card) (tight_pos i) hz'.2 hgap
    linarith [hc.improve hs hm.large hm.fine,tight_pos i]

theorem Span.one (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) (hm : Mesh L s i U) (hr : Runs D (dt s i U) (slices i U) d)
    (hz : z ∈ Set.Icc (0:ℝ) (topZ L i)) {x : Site L} (hx : x ∉ D) :
    d.trial.fully z {x} ≤ tight i := by
  have he := w.closed hd hc hs hm z hz _
    (asks hr (singleton_nonempty x) (sparse_six (by simp)) (disjoint_singleton_left.mpr hx))
  simpa [ask] using! he (show gap L (tight i)*({x} : Finset _).card ≤ 1-z by
    have h := hz.2
    rw [topZ,endPoint] at h
    have hh : (1:ℝ) ≤ length i := by exact_mod_cast (show 1 ≤ length i by unfold length; omega)
    rw [card_singleton,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left hh (gap_pos L (tight_pos i)).le).trans (by linarith))

end Dyson.Puncture
