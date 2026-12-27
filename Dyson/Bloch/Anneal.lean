module
public import Dyson.Bloch.Risk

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

variable {t u b : ℝ} {j : ℕ}

theorem assess_div (a : Circuit L) (z : ℝ) (P : Finset (Site L))
    (f : a.Ω → Finset (Site L) → ℝ) (d : ℝ) :
    assess a.trial z P (fun r B => f r B / d) = assess a.trial z P f / d := by
  simp only [div_eq_inv_mul,assess_scale]

structure Tame (L N i : ℕ) [NeZero L] (p z : ℝ) : Prop where
  speed : 120*p ≤ 1
  range : z ∈ Set.Ico (0:ℝ) 1
  one : ∀ d : Circuit L, Built p N d → ∀ x, d.trial.fully z {x} ≤ common i
  risk : ∀ r n, Window L r n → Risk L N p z r n (hazard i r)

theorem Room.tame (hl : Room L i z) (hm : Mesh L s i U) (hs : Bracket s i) (hc : Cold i)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : wallRate (sparseRate i) ≤ Geometry.debit) :
    Tame L (slices i U) i (dt s i U) z :=
  ⟨hm.speed,hz,fun _ ha => hl.single hm hs hc hz ha,fun _ _ => hl.risk hm hs hc hz hb⟩

theorem Tame.card (h : Tame L N i p z) (ha : Built p N a) (hj : j ≤ N) :
    assess a.trial z ∅ (fun y B => (((a.track y B).state j).card:ℝ)) ≤
      (L:ℝ)^3 * common i := by
  obtain ⟨d,hd,he⟩ := ha.observe h.speed hj z ∅
  rw [he (fun B => (B.card:ℝ)),← assess_statistic]
  let χ := fun (x : Site L) (_ : d.Ω) (B : Finset (Site L)) =>
    if ({x}:Finset (Site L)) ⊆ B then (1:ℝ) else 0
  have ht : (fun (_ : d.Ω) (B : Finset (Site L)) => (B.card:ℝ)) =
      fun y B => ∑ x, χ x y B := by ext; simp [χ]
  rw [ht,assess_sum]
  refine (sum_le_card_nsmul _ _ (common i) (fun x _ => ?_)).trans_eq ?_
  · simp only [χ,assess_statistic]
    exact (d.trial.fully_eq z {x}).ge.trans (h.one d hd x)
  · simp [nsmul_eq_mul]

theorem Tame.damage (h : Tame L N i p z) (ha : Built p N a) (hj : j ≤ N) (hw : Window L r n) :
    assess a.trial z ∅ (fun y B => Dyson.Bloch.damage ((a.track y B).state j) r n) ≤
      (L:ℝ)^3 * hazard i r := by
  rw [show (fun y B => Dyson.Bloch.damage ((a.track y B).state j) r n) =
    (fun y B => ∑ x, bad ((a.track y B).state j) x r n) from rfl]
  rw [assess_sum _ _ _ _ (fun x y B => bad ((a.track y B).state j) x r n)]
  exact (sum_le_card_nsmul _ _ _ fun _ _ => (h.risk _ _ hw).at_time ha h.speed hj _ _).trans_eq
    (by simp [nsmul_eq_mul])

def thermalCap (L : ℕ) [NeZero L] (i : ℕ) (t u : ℝ) :=
  torHeat L t + Real.exp (-(chargeRate*u/2)) + common i*scar L t u + 12*t*hazard i 200

theorem Tame.static (h : Tame L N i p z) (ha : Built p N a) (hj : j ≤ N)
    (hw : Window L 200 n) (ht : Band t u) :
    assess a.trial z ∅ (fun y B => Dyson.Bloch.static ((a.track y B).state j) t u n) ≤
      (L:ℝ)^3 * thermalCap L i t u := by
  unfold Dyson.Bloch.static
  simp only [mul_comm _ (scar L t u),assess_add,assess_scale,
    assess_const a.trial ∅ (z := z) ⟨h.range.1,h.range.2.le⟩]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.card ha hj)
    (scar_pos ht L))) (mul_le_mul_of_nonneg_left (h.damage ha hj hw)
      (mul_nonneg (by norm_num) ht.time.le))).trans_eq ?_
  unfold thermalCap; ring

def clockCap (L : ℕ) [NeZero L] (i j : ℕ) (s u E : ℝ) :=
  thermalCap L i (j*s) u + 5*j*E

theorem Tame.moment (h : Tame L N i p z) (ha : Built p N a) (hn : 0 < N)
    (hw : Window L 200 n) (ht : Band (j*s) u) :
    assess a.trial z ∅ (fun y B => momentCost (a.track y B) N j s u n) ≤
      (L:ℝ)^3 * clockCap L i j s u (err L p N) := by
  rw [show (fun y B => momentCost (a.track y B) N j s u n) =
    (fun y B => ((∑ l ∈ Finset.range N, Dyson.Bloch.static ((a.track y B).state l) (j*s) u n) / N) +
      (L:ℝ)^3*(5*j*(a.track y B).loss N)) from rfl]
  rw [assess_add,assess_div,assess_sum _ _ _ _
    (fun l y B => Dyson.Bloch.static ((a.track y B).state l) (j*s) u n),
    assess_scale,assess_scale,clockCap,mul_add]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    exact (sum_le_card_nsmul _ _ _ (fun l hl => h.static ha (mem_range.mp hl).le hw ht)).trans_eq
      (by rw [nsmul_eq_mul,card_range,mul_comm])
  · have := (ha.checked h.speed).fee (z := z) ⟨h.range.1,h.range.2.le⟩ ∅
    gcongr

theorem Tame.weather (h : Tame L N i p z) (ha : Built p N a) (hn : 0 < N)
    (hw : Window L k n) :
    assess a.trial z ∅ (fun y B => Dyson.Bloch.weather (a.track y B) N k n) ≤
      (L:ℝ)^3 * hazard i k := by
  unfold Dyson.Bloch.weather
  rw [assess_div,assess_sum _ _ _ _
    (fun l y B => Dyson.Bloch.damage ((a.track y B).state (l+1)) k n),div_le_iff₀ (by positivity)]
  exact (sum_le_card_nsmul _ _ _ (fun l hl => h.damage ha (mem_range.mp hl) hw)).trans_eq
    (by rw [nsmul_eq_mul,card_range,mul_comm])

end Dyson.Bloch
