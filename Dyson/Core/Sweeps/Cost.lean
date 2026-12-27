module
public import Dyson.Core.Sweeps.Observe

/-! Annealed return estimates for arbitrary circuits. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps.Circuit
open Finset Matrix Network Exposure Pass Ports Dyson.Core.Geometry Pass.Track
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L N n t r k T : ℕ} [NeZero L] {p z δ A : ℝ}
variable {a b : Circuit L} {P : Finset (Site L)}

def Risk (L N : ℕ) [NeZero L] (p z : ℝ) (r n : ℕ) (δ : ℝ) :=
  ∀ a : Circuit L, Built p N a → ∀ x, a.trial.statistic z (fun B => bad B x r n) ≤ δ

theorem Risk.at_time (h : Risk L N p z r n δ) (ha : Built p N a) (hp : 120*p ≤ 1)
    (ht : t ≤ N) (P : Finset (Site L)) (x : Site L) :
    assess a.trial z P (fun s B => bad ((a.track s B).state t) x r n) ≤ δ := by
  obtain ⟨b,hb,he⟩ := ha.observe hp ht z P
  rw [he (fun B => bad B x r n)]
  exact h b hb _

theorem sum_errors (a : Circuit L) (u : a.Ω → Finset (Site L) → Track L)
    (P : Finset (Site L)) (z : ℝ) (r n T : ℕ)
    (h : ∀ x t, t ≤ 4*T →
      assess a.trial z P (fun s B => (u s B).outlay r n x t) ≤ δ) :
    assess a.trial z P (fun s B => (u s B).cloud P r n T) ≤
      P.card * ((4*(T:ℝ)+1)*δ) := by
  have he (x : Site L) : assess a.trial z P (fun s B => (u s B).errors r n (4*T) x) ≤
      (4*(T:ℝ)+1)*δ := by
    rw [show (fun s B => (u s B).errors r n (4*T) x) =
      (fun s B => ∑ t ∈ range (4*T+1), (u s B).outlay r n x t) from rfl]
    rw [assess_sum _ _ _ _ (fun t s B => (u s B).outlay r n x t)]
    refine (sum_le_card_nsmul _ _ _ (fun t ht => h x t (Nat.le_of_lt_succ
      (mem_range.mp ht)))).trans_eq ?_
    simp [nsmul_eq_mul]
  unfold cloud
  rw [assess_sum _ _ _ _ (fun x s B => (u s B).errors r n (4*T) x)]
  exact (sum_le_card_nsmul _ _ _ (fun x _ => he x)).trans_eq (nsmul_eq_mul ..)

theorem Built.errors (ha : Built p (4*T) a) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h : Risk L (4*T) p z r n δ) (P : Finset (Site L)) :
    assess a.trial z P (fun s B => (a.track s B).cloud P r n T +
      ((a.track s B).back (4*T)).cloud P r n T) ≤
      2*(P.card*((4*(T:ℝ)+1)*(stray p (4*T) r + δ))) := by
  have hc := ha.checked hp
  rw [assess_add,two_mul]
  apply add_le_add
  · apply sum_errors
    intro x t ht
    unfold outlay
    rw [assess_add]
    exact add_le_add (hc.forward hz _ ht _ _) (h.at_time ha hp ht _ _)
  · apply sum_errors a (fun s B => (a.track s B).back (4*T))
    intro x t ht
    unfold outlay
    rw [assess_add]
    exact add_le_add (hc.reverse hz _ ht _ _) (h.at_time ha hp (Nat.sub_le _ t) _ _)

def costCeiling (L : ℕ) [NeZero L] (K k r T : ℕ) (p z A δ : ℝ) :=
  constantPrice L K z + heatPrice A K k +
    lossPrice A K * err L p (4*T) +
    errorPrice A T * (2*(K*((4*(T:ℝ)+1)*(stray p (4*T) r + δ))))

theorem Built.price_le (ha : Built p (4*T) a) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h : Risk L (4*T) p z r n δ)
    (hA : 0 ≤ A) (P : Finset (Site L)) (k : ℕ) :
    assess a.trial z P (fun s B => (a.track s B).price P k r n T z A) ≤
      costCeiling L P.card k r T p z A δ := by
  have hf := fee_pos
  unfold Track.price costCeiling
  rw [assess_add,assess_add,assess_const _ _ hz,assess_scale,assess_scale]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((ha.checked hp).fee hz _) (by unfold lossPrice; positivity)))
    (mul_le_mul_of_nonneg_left (ha.errors hp hz h _) (by unfold errorPrice; positivity))

theorem Checked.price_nonneg (ha : Checked p (4*T) a) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hA : 0 ≤ A) (P : Finset (Site L)) (k r n : ℕ) :
    0 ≤ assess a.trial z P (fun s B => (a.track s B).price P k r n T z A) := by
  apply assess_nonneg _ _ ⟨hz.1,hz.2.le⟩
  intro s B
  have hc {u : Track L} (hu : u.Valid p (4*T)) : 0 ≤ u.cloud P r n T := by
    refine sum_nonneg fun i _ => sum_nonneg fun t ht =>
      add_nonneg ?_ (bad_pos _ _ _ _)
    have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
    exact sum_nonneg fun _ _ => by split; exact le_rfl; exact (hu.prefix ht').forward.nonneg _ _
  have hv := ha.valid s B
  have := hc hv
  have := hc hv.reverse
  have := fee_pos
  have := mass_pos
  have := hv.loss_pos
  have := sub_pos.mpr hz.2
  unfold Track.price constantPrice heatPrice lossPrice errorPrice
  positivity

end Dyson.Core.Sweeps.Circuit
