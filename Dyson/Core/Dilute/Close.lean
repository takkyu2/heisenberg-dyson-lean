module
public import Dyson.Core.Dilute.Spacing

/-! Close the sparse-set bootstrap. All quantitative hypotheses
below involve only the numerical parameters of the finite circuit. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Finset Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L r n K N j k T : ℕ} [NeZero L] {a z p : ℝ}
variable {d : Circuit L}

def valid (L N : ℕ) [NeZero L] (p a z : ℝ) := ValidAt (tests L N p) (gap L a) a z

def spoil (a : ℝ) (K r : ℕ) := (1/2:ℝ)^K + badBound (inflated a) r

theorem spoil_pos (a : ℝ) (K r : ℕ) : 0 < spoil a K r := by
  unfold spoil badBound nearBill wallBill
  have := Geometry.debit_pos
  have := wallRate_nonneg (inflated a)
  have := vol_pos r
  have := vol_pos (20*r)
  have := vol_pos 41
  have := vol_pos 20
  have := vol_pos (20*20)
  positivity

theorem Wide.small (w : Wide L a K) (hd : Built p N d) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ y ∈ Set.Icc (0:ℝ) z, valid L N p a y) :
    SmallTests d.trial z (cut L a) (inflated a) := by
  intro S hs hS
  have hp := gap_pos L w.range.1
  have hc : gap L a * S.card ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS.card) hp.le).trans w.moving⟩
  have ht := large_test w.range.1.le hz h (member hd hs hS) hc (cut L a)
  exact ht.trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le w.range.1.le)
    (cut_inflation L w.range.1) _)

theorem Wide.dense (w : Wide L a K) (hd : Built p N d) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : z ≤ endPoint L a K) (h : valid L N p a z) :
    d.trial.event z (fun B => cut L a < B.card) ≤ (1/2)^K := by
  refine d.trial.dense_tail hz w.range.1 (separated L K) _ _ w.pack ?_
  intro S hs hc
  have ht : S.Nonempty := card_pos.mp (hc.symm ▸ w.length)
  have ha := h _ (member hd ht (apart_sparse hs hc))
  change gap L a * S.card ≤ 1-z → d.trial.fully z S ≤ a^S.card at ha
  rw [hc] at ha
  exact ha (by unfold endPoint at he; linarith)

theorem Wide.risk (w : Wide L a K) (hw : Window L r n)
    (hb : wallRate (inflated a) ≤ Geometry.debit) (hz : z ∈ Set.Icc (0:ℝ) (endPoint L a K))
    (h : ∀ y ∈ Set.Icc (0:ℝ) z, valid L N p a y) :
    Risk L N p z r n (spoil a K r) := by
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (end_le L K w.range.1)⟩
  intro d hd x
  have hf := (w.small hd hz' h).failure hz' hb hw.width hw.enough w.cap (Dyson.Core.Geometry.point x) r
  have he := hf.trans (add_le_add (w.dense hd hz' hz.2 (h z ⟨hz.1,le_rfl⟩)) le_rfl)
  refine le_trans ?_ he
  apply d.trial.statistic_mono hz'
  intro B
  by_cases hg : Good (Dyson.Core.Geometry.point x) r n B <;> simp [bad,hg]

def localError (L K k r T : ℕ) [NeZero L] (p a A : ℝ) :=
  defect A k (err L p (4*T)) (stray p (4*T) r + spoil a K r)

structure Ready (L K k r n j T : ℕ) [NeZero L] (p a : ℝ) : Prop where
  wide : Wide L a K
  window : Window L r n
  walls : wallRate (inflated a) ≤ Geometry.debit
  speed : 120*p ≤ 1
  time : Timing p T k r
  overlap : 20*r ≤ 2^j
  improve : localError L K k r T p a (allowance j) ≤ a/4

theorem Ready.closed (h : Ready L K k r n j T p a) :
    ∀ z ∈ Set.Icc (0:ℝ) (endPoint L a K), valid L (4*T) p a z := by
  refine continuation h.wide.range (end_le _ _ h.wide.range.1) ?_
  intro z hz ih q hq hc
  obtain ⟨d,hd,P,hP,hs,rfl⟩ := hq
  have hz' : z ∈ Set.Ico (0:ℝ) 1 :=
    ⟨hz.1,hz.2.trans_lt (end_lt L h.wide.range.1 h.wide.length)⟩
  have hr := h.wide.risk h.window h.walls hz ih
  have hA : 0 ≤ allowance j := by unfold allowance Dyson.Core.Geometry.multiplicity; positivity
  have he := hd.estimate h.speed hz' h.time h.window hP (Sparse_overlap hs h.overlap)
    hA (spoil_pos _ _ _).le hr
  change d.trial.fully z P ≤ (a/2)^P.card
  change d.trial.fully z P ≤ (modeTerm L P.card z +
    localError L K k r T p a (allowance j))^P.card at he
  refine he.trans (pow_le_pow_left₀ ?_ ?_ _)
  · have := fee_pos
    have := mass_pos
    have := spoil_pos a K r
    have := sub_pos.mpr hz'.2
    unfold modeTerm localError defect err stray scale
    positivity
  · have hm := mode_le (K := P.card) h.wide.range.1 hz'.2 hc
    linarith [h.improve,h.wide.range.1]

theorem Ready.singleton (h : Ready L K k r n j T p a) (hd : Built p (4*T) d)
    (hz : z ∈ Set.Icc (0:ℝ) (endPoint L a K)) (x : Site L) :
    d.trial.fully z {x} ≤ modeTerm L 1 z + localError L K k r T p a 1 := by
  have hz' : z ∈ Set.Ico (0:ℝ) 1 :=
    ⟨hz.1,hz.2.trans_lt (end_lt L h.wide.range.1 h.wide.length)⟩
  have hr := h.wide.risk h.window h.walls hz (N := 4*T) (p := p)
    (fun y hy => h.closed y ⟨hy.1,hy.2.trans hz.2⟩)
  simpa only [card_singleton,pow_one,localError] using hd.estimate h.speed hz' h.time h.window
    (singleton_nonempty x) (single_overlap x r) zero_le_one (spoil_pos _ _ _).le hr

end Dyson.Core.Dilute
