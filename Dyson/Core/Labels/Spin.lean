module
public import Dyson.Core.Labels.Coin

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}

theorem product (h : ℝ) (a : Lift α) (f : Finset α → ℝ) :
    phase h a.perm * draw h a.perm f = duet a (exp (-h)) 0 (fun B _ => f B) := by
  rw [draw_eq,forget,Finset.mul_sum]
  exact sum_congr rfl fun B _ => by
    rw [weight,← mul_assoc,mul_div_cancel₀ _ (phase_pos _ _).ne']

theorem two (z : ℝ) (a : Lift α) (x : α) :
    duet a z 0 (fun B _ => seen x B) = 2 * ∑ D ∈ domain a, z^D.card * seen x D := by
  rw [← marginal a z 0 (seen x),two_mul]
  conv => rhs; arg 1; rw [← fair]
  simp only [duet,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun B _ => sum_congr rfl fun D hD => ?_
  by_cases hx : x ∈ D
  · have hb := (mem_filter.mp hD).2 hx
    simp [seen,Ledger.one,hx,hb]
  simp [seen,Ledger.one,hx]

theorem charge (h : ℝ) (π : Equiv.Perm α) (x : α) :
    phase h π * draw h π (seen x) =
      2 * ∑ σ : Spin α, if paint (plain π) σ = σ then
        exp (-h)^(down σ).card * seen x (down σ) else 0 := by
  change phase h (plain π).perm * draw h (plain π).perm (seen x) = _
  rw [product h (plain π),two,domain,sum_filter,← Equiv.sum_comp (spinSets α)]
  congr 1
  exact sum_congr rfl fun σ _ => by
    change (if Closed (plain π) (down σ) then _ else _) = _
    simp only [down_fixed,eq_comm (a:=σ)]
    rfl

theorem count (hs : 0 ≤ s) (h : ℝ) (x : Site L) :
    ∑ π, priorPerm L s π * (phase h π * draw h π (seen x)) =
      2 * (pinZ L s h ∅ - pinZ L s h {x}) := by
  simp only [charge,Finset.mul_sum,mul_left_comm _ (2:ℝ)]
  rw [sum_comm]
  unfold pinZ
  rw [soft_spin,soft_spin,← sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]
  simp only [priorPerm_spin hs]
  by_cases hx : x ∈ down σ
  · simp [seen,Ledger.one,hx]
    rw [← priorPerm_spin hs,Finset.sum_mul]
    simp [ite_mul]
  simp [seen,Ledger.one,hx]

theorem observed [NeZero q] (hs : 0 ≤ s) (h : ℝ) (x : Site L) :
    clock s h (fun u : Room L q => draw h u.1 (seen x)) = avoidProb L s h x := by
  rw [clock_perm s h (fun π => draw h π (seen x)),count hs,avoidProb,softProb,blocked_difference]
  rfl

theorem observed_total [NeZero q] (hs : 0 ≤ s) (h : ℝ) (L : ℕ) [NeZero L] :
    clock s h (fun u : Room L q => ∑ x, draw h u.1 (mobile x)) =
      Fintype.card (Site L) * (2*mL L s h) := by
  have hv := volume_pos L
  have he := avoidDensity_eq (L:=L) hs h
  rw [avoidDensity,div_eq_iff hv.ne'] at he
  have hc (x : Site L) : clock s h (fun u : Room L q => draw h u.1 (mobile x)) =
      1 - avoidProb L s h x := by
    simp only [show mobile x = (fun _ => 1) - seen x from funext (complements x),
      map_sub,draw_const]
    rw [← observed (q:=q) hs]
    conv => rhs;arg 1;rw [← clock_const (k:=q) (L:=L) hs h 1]
    simp only [clock_sum,mul_sub,sum_sub_distrib]
  rw [sum_clock]
  simp_rw [hc]
  rw [sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul,volume,Nat.cast_pow]
  ring

end Dyson.Core.Labels
