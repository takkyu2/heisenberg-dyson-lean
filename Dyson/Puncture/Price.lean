module
public import Dyson.Puncture.Rotate

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

open Dyson.Core.Pass.Track
variable {a b : Circuit L}
attribute [local irreducible] Dyson.Core.Geometry.ball

theorem pipe_raise (D : Finset (Site L)) (u : Track L) (t n : ℕ) :
    (raise D u).pipe t n = u.pipe t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pipe,pipe,ih]; rfl

theorem spread_raise (D : Finset (Site L)) (u : Track L) (x : Site L) (t : ℕ) :
    (raise D u).spread x t = u.spread x t := by rw [spread,spread,pipe_raise]

theorem back_raise (D : Finset (Site L)) (u : Track L) (n : ℕ) :
    (raise D u).back n = raise D (u.back n) := rfl

def Threat (D : Finset (Site L)) (N : ℕ) (p z : ℝ) (r n : ℕ) (δ : ℝ) :=
  ∀ a : Circuit L, Runs D p N a → ∀ x, a.trial.statistic z (fun B => bad (B ∪ D) x r n) ≤ δ

theorem Threat.at_time (h : Threat D N p z r n δ) (ha : Runs D p N a) (hp : 120*p ≤ 1)
    (ht : t ≤ N) (P : Finset (Site L)) (x : Site L) :
    assess a.trial z P (fun s B => bad ((a.track s B).state t ∪ D) x r n) ≤ δ := by
  obtain ⟨b,hb,he⟩ := ha.observe hp ht z P
  rw [he (fun B => bad (B ∪ D) x r n)]
  exact h b hb _

theorem Runs.errors (ha : Runs D p (4*T) a) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h : Threat D (4*T) p z r n δ) (P : Finset (Site L)) :
    assess a.trial z P (fun s B => (raise D (a.track s B)).cloud P r n T +
      ((raise D (a.track s B)).back (4*T)).cloud P r n T) ≤
      2*(P.card*((4*(T:ℝ)+1)*(stray p (4*T) r + δ))) := by
  have hc := ha.checked hp
  rw [assess_add,two_mul]
  apply add_le_add
  · apply sum_errors a (fun s B => raise D (a.track s B))
    intro x t ht
    unfold outlay
    simp only [spread_raise,assess_add]
    exact add_le_add (hc.forward hz _ ht _ _) (h.at_time ha hp ht _ _)
  · apply sum_errors a (fun s B => (raise D (a.track s B)).back (4*T))
    intro x t ht
    unfold outlay
    simp only [back_raise,spread_raise,assess_add]
    exact add_le_add (hc.reverse hz _ ht _ _) (h.at_time ha hp (Nat.sub_le _ t) _ _)

theorem Runs.price_le (ha : Runs D p (4*T) a) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h : Threat D (4*T) p z r n δ)
    (hA : 0 ≤ A) (P : Finset (Site L)) (k : ℕ) :
    assess a.trial z P (fun s B => (raise D (a.track s B)).price P k r n T z A) ≤
      costCeiling L P.card k r T p z A δ := by
  have hf := fee_pos
  unfold Track.price costCeiling
  rw [assess_add,assess_add,assess_const _ _ hz,assess_scale,assess_scale]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((ha.checked hp).fee hz _) (by unfold lossPrice; positivity)))
    (mul_le_mul_of_nonneg_left (ha.errors hp hz h _) (by unfold errorPrice; positivity))

theorem Proof.price_nonneg (ha : Proof D p (4*T) a) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hA : 0 ≤ A) (P : Finset (Site L)) (k r n : ℕ) :
    0 ≤ assess a.trial z P (fun s B => (raise D (a.track s B)).price P k r n T z A) := by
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

end Dyson.Puncture
