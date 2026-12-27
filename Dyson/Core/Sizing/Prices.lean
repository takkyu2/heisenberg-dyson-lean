module
public import Dyson.Core.Sizing.Small

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

theorem price_grade (s b : ℝ) (d : ℕ) :
    Grade (fun L => Relax.price s b d (length d L)) 1300 := by
  have ha := ((ball_grade d 20).add (Grade.const 1)).pow 2
  have hb := ((ha.mul (Grade.const (tariff d^2))).mul (ball_grade d 24)).mul (Grade.const 2)
  exact (hb.divc (openFloor s b)).up (by decide)

theorem aggregate_grade (s b : ℝ) (d : ℕ) :
    Grade (fun L => aggregate d (length d L) s b) 1400 := by
  have ha := (((ball_grade d 20).add (Grade.const 1)).mult 2).mul (Grade.const (tariff d))
  have ht := (Grade.const 2).add (((Grade.const (12*s)).add (length_grade d)).mult 16)
  have hu := (ht.mult 3).add (Grade.const (3/b))
  exact (((ha.pow 2).mul (ball_grade d 24)).mul hu).up (by decide)

theorem q_grade (s b : ℝ) (d : ℕ) :
    Grade (fun L => qRate d (length d L) s b) 1600 :=
  ((Grade.const 1).add ((((Grade.const s).add (length_grade d)).mult 192).mul
    (aggregate_grade s b d))).up (by decide)

theorem level_grade (d : ℕ) :
    Grade (fun L => levelPrice (Nat.log 2 L) (length d L)) 140 :=
  (((log_grade.mult 6).mul (length_grade d)).add ((length_grade d).mult 2)).up (by decide)

theorem loss_grade (s b : ℝ) (d : ℕ) :
    Grade (fun L => lossPrice L d (length d L) s b (rate L)) (-196000) := by
  have ha := ((rate_grade.pow 2).mult 32).mul (((level_grade d).add
      (((length_grade d).pow 2).mult 72)).pow 2)
  have hb := (rate_grade.mult 2).mul ((level_grade d).frac side_recip)
  have hc := (((((Grade.const s).add (length_grade d)).mul (Grade.const 768)).mul
    (q_grade s b d)).mul (rate_grade.pow 2)).mul (((length_grade d).mult 9).pow 2)
  exact ((((ha.mul (aggregate_grade s b d)).add hb).add hc).mul
    (ball_grade d 4)).up (by decide)

theorem Grade.below (h : Grade f r) (hr : r < 0) (hp : 0 < p) :
    ∀ᶠ L in atTop, f L ≤ p := (h.tiny hr).eventually (ge_mem_nhds hp)

theorem Grade.compare {x y : ℕ → ℝ} (h : Grade x r) (k : Grade (fun L => (y L)⁻¹) q)
    (hk : r+q < 0) (hy : ∀ᶠ L in atTop, 0 < y L) :
    ∀ᶠ L in atTop, x L < y L := by
  filter_upwards [((h.frac k).tiny hk).eventually (gt_mem_nhds zero_lt_one),hy] with L ha hb
  exact (div_lt_one hb).mp ha

theorem count_pos (L : ℕ) : 0 < (count L:ℝ) := by rw [count_eq]; have := a_pos L;positivity
theorem cap_pos (L : ℕ) : 0 < cap L := by unfold cap;have := a_pos L;positivity

theorem cap_recip : Grade (fun L => (cap L)⁻¹) (-2000) := Grade.recip.invPow 2000

theorem prices (s b : ℝ) (d : ℕ) : ∀ᶠ L : ℕ in atTop,
    10*length d L < L ∧ 4 ≤ count L ∧ 4*cap L ≤ count L ∧
    vol (4*length d L) ≤ cap L ∧ Relax.price s b d (length d L) ≤ cap L ∧
    qRate d (length d L) s b*(rate L*(9*length d L)) ≤ 1/256 ∧
    lossPrice L d (length d L) s b (rate L) ≤ 1/4 ∧
    4*lossPrice L d (length d L) s b (rate L)*((count L^2:ℕ):ℝ) ≤ 1 := by
  have hc := Eventually.of_forall (f:=atTop) count_pos
  have hw := Eventually.of_forall (f:=atTop) cap_pos
  have hl : ∀ᶠ L : ℕ in atTop, 0 < (L:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with L hL; positivity
  have hq := (q_grade s b d).mul (rate_grade.mul ((length_grade d).mult 9))
  have hh := loss_grade s b d
  filter_upwards [((length_grade d).mult 10).compare side_recip (by decide) hl,
    (Grade.const 4).compare count_recip (by decide) hc,
    (cap_grade.mult 4).compare count_recip (by decide) hc,
    (ball_grade d 4).compare cap_recip (by decide) hw,
    (price_grade s b d).compare cap_recip (by decide) hw,
    hq.below (by decide) (show (0:ℝ)<1/256 by norm_num),
    hh.below (by decide) (show (0:ℝ)<1/4 by norm_num),
    ((hh.mult 4).mul (count_grade.pow 2)).below (by decide) zero_lt_one]
    with L h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [Nat.cast_pow]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂.le,h₃.le,h₄.le,h₅.le,h₆,h₇,h₈⟩

end Dyson.Core.Sizing
