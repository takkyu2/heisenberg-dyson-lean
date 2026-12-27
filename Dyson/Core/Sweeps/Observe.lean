module
public import Dyson.Core.Sweeps.Split

/-! Observe an intermediate state using a new reference cut.
All fixed pins, including the test pins, are retained. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps.Circuit
open Finset Matrix Network Exposure Pass Ports Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L] {p z : ℝ} {n m t : ℕ}
variable {a b c : Circuit L}

theorem append_pins (a : Circuit L) (z : ℝ) (P : Finset (Site L)) (t : ℕ)
    (f : Finset (Site L) → ℝ) :
    assess a.trial z P (fun r B => f ((a.track r B).state t)) =
      assess (a.join (pins P)).trial z ∅
      (fun r B => f (((a.join (pins P)).track r B).state t)) := by
  let b := a.join (pins P)
  let σ : a.Ω ≃ b.Ω := (Equiv.prodPUnit _).symm
  have hw (r : a.Ω) : b.trial.wt (σ r) = a.trial.wt r := mul_one _
  have ha (r : a.Ω) : Aligned (Equiv.refl _) (extra (a.trial.wire r) P)
      (extra (b.trial.wire (σ r)) ∅) := by
    have he : b.trial.wire (σ r) = extra (a.trial.wire r) P := rfl
    rw [he,extra_extra,union_empty]
    exact ⟨fun _ => rfl,fun _ _ => by simp [send]⟩
  rw [assess_change a.trial b.trial z P ∅ σ (fun _ => Equiv.refl _) hw ha]
  have he (r : a.Ω) : (a.join (pins P)).film (σ r) = a.film r := List.append_nil _
  simp [track,he,send]

theorem rotate_split (h : Checked p t b) (c : Circuit L) (z : ℝ)
    (f : Finset (Site L) → ℝ) :
    assess (b.join c).trial z ∅ (fun r B => f (((b.join c).track r B).state t)) =
      (c.join b).trial.statistic z f := by
  have he (r : (b.join c).Ω) (B : Finset (Site L)) :
      ((b.join c).track r B).state t = b.trial.next B r.1 := by
    rw [track,clock_state,← h.len r.1]
    change arrive B ((b.film r.1 ++ c.film r.2).take (b.film r.1).length) = _
    rw [List.take_left,h.close]
  simp only [he]
  exact assess_rotate b.trial z c.trial f

theorem Built.observe (h : Built p n a) (hp : 120*p ≤ 1) (ht : t ≤ n)
    (z : ℝ) (P : Finset (Site L)) :
    ∃ b, Built p n b ∧ ∀ f : Finset (Site L) → ℝ,
      assess a.trial z P (fun r B => f ((a.track r B).state t)) = b.trial.statistic z f := by
  have ha : Built p n (a.join (Circuit.pins P)) := h.join (.pins _)
  obtain ⟨b,c,hb,hc,hs⟩ := ha.split t ht
  refine ⟨c.join b,by simpa only [Nat.sub_add_cancel ht] using hc.join hb,fun f => ?_⟩
  rw [append_pins,hs.assess_state,rotate_split (hb.checked hp)]

def stray (p : ℝ) (n r : ℕ) := scale p n / 2^r

theorem Checked.forward (h : Checked p n a) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P : Finset (Site L)) (ht : t ≤ n) (x : Site L) (r : ℕ) :
    assess a.trial z P (fun s B => leak ((a.track s B).spread x t) x r) ≤ stray p n r := by
  obtain ⟨U,hu,hU⟩ := h.high
  rw [stray,le_div_iff₀ (by positivity),mul_comm,← assess_scale]
  have hk := limitAt.sum univ (fun j s => boost (a.film s) x j) (U x) (hU x)
  refine le_trans (assess_mono a.trial P hz ?_) ((hk.mono (hu.left x)).assess_le hz P)
  intro s B _
  exact clock_left B (h.each s) (by rw [h.len]; exact ht) x r

theorem Checked.reverse (h : Checked p n a) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P : Finset (Site L)) (ht : t ≤ n) (x : Site L) (r : ℕ) :
    assess a.trial z P (fun s B => leak (((a.track s B).back n).spread x t) x r) ≤
      stray p n r := by
  obtain ⟨U,hu,hU⟩ := h.high
  rw [stray,le_div_iff₀ (by positivity),mul_comm,← assess_scale]
  have hk := limitAt.sum univ (fun j s => boost (a.film s) j x) (Uᵀ x) (fun j => hU j x)
  refine le_trans (assess_mono a.trial P hz ?_) ((hk.mono (hu.right x)).assess_le hz P)
  intro s B _
  rw [← h.len s]
  exact clock_right B (h.each s) (by rw [h.len]; exact ht) x r

end Dyson.Core.Sweeps.Circuit
