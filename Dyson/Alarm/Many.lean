module
public import Dyson.Alarm.Early
public import Dyson.Census.Marks

@[expose] public section
noncomputable section
namespace Dyson.Alarm
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed
open Dyson.Core.Bridge (Apart)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}

def Cooled (μ : Mesh L) (D₀ : ℕ) (r : Story L) (x : Site L) :=
  boost μ (ball x D₀) r.reverse x < exp (D₀/16:ℝ)

def Rings (μ : Mesh L) (D₀ k : ℕ) (r : Story L) (x : Site L) :=
  ¬ (Quiet x (r.take k) ∧ Cooled μ D₀ r x)

theorem many {β : Type} (ν : Avg β) {P : β → Prop} {F : β → Site L → ℝ}
    (ht : 0 < t) (hp : ∀ a i, 0 ≤ F a i)
    (h1 : ∀ a, P a → ∀ i ∈ S, t ≤ F a i)
    (h2 : ν (fun a => ∏ i ∈ S, F a i) ≤ z^S.card) :
    ν (fun a => one (P a)) ≤ (z/t)^S.card := by
  rw [div_pow,le_div_iff₀ (by positivity),← Avg.mul]
  apply le_trans _ h2
  apply Avg.mono;intro a
  rw [Ledger.one];split
  next ha =>
    rw [one_mul,← prod_const];exact prod_le_prod₀ (fun _ _ => ht.le) (h1 a ha)
  rw [zero_mul];exact prod_nonneg (fun _ _ => hp ..)

theorem sub {E : Finset (Site L)} (ha : Apart D₀ S) (he : E ⊆ S) : Apart D₀ E :=
  fun i hi j hj => ha i (he hi) j (he hj)

theorem either {β : Type} (ν : Avg β) (S : Finset (Site L))
    (U V : β → Site L → Prop) (hr : ρ ∈ Set.Icc (0:ℝ) (1/2))
    (hu : ∀ T ⊆ S, ν (fun a => one (∀ i ∈ T, U a i)) ≤ (ρ^218)^T.card)
    (hv : ∀ T ⊆ S, ν (fun a => one (∀ i ∈ T, V a i)) ≤ (ρ^218)^T.card) :
    ν (fun a => one (∀ i ∈ S, ¬ (¬U a i ∧ ¬V a i))) ≤ (ρ^108)^S.card := by
  have hr' : ρ ≤ 1 := hr.2.trans (by norm_num)
  apply le_trans (Census.union_est _ (fun T a =>
    (∀ i ∈ T, U a i) ∧ (∀ i ∈ S \ T, V a i)) ν S.powerset ?_ (C:=(ρ^109)^S.card) ?_)
  · rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    exact pow_le_pow_left₀ (by have := hr.1;positivity) (by
      rw [show 109 = 108+1 by rfl,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hr.2 (pow_nonneg hr.1 108)]) _
  · intro a ha
    refine ⟨S.filter (U a),mem_powerset.mpr (filter_subset ..),
      fun i hi => (mem_filter.mp hi).2,?_⟩
    intro i hi
    obtain ⟨his,hit⟩ := mem_sdiff.mp hi
    exact by_contradiction fun hn => ha _ his ⟨fun h => hit (mem_filter.mpr ⟨his,h⟩),hn⟩
  intro T hT
  have ht := mem_powerset.mp hT
  by_cases hk : S.card ≤ 2*T.card
  · apply le_trans _ ((hu T ht).trans ?_)
    · apply Avg.mono;intro a;unfold Ledger.one;split_ifs <;> norm_num <;> tauto
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one hr.1 hr' (by omega)
  apply le_trans _ ((hv (S \ T) sdiff_subset).trans ?_)
  · apply Avg.mono;intro a;unfold Ledger.one;split_ifs <;> norm_num <;> tauto
  rw [← pow_mul,← pow_mul,card_sdiff_of_subset ht]
  exact pow_le_pow_of_le_one hr.1 hr' (by omega)

theorem rings (hm : Slow μ) (hh : 0 ≤ h) (ha : Apart D₀ S)
    (hr : ρ ∈ Set.Icc (0:ℝ) (1/2)) (hz : 0 < z) (hk : k ≤ n)
    (he : exp (z*(48*(k*μ.d)))/z ≤ ρ^218)
    (hf : exp (486*(n*μ.d))/exp (D₀/16:ℝ) ≤ ρ^218) :
    team μ n hh (fun a => one (∀ x ∈ S, Rings μ D₀ k a.1 x)) ≤ (ρ^108)^S.card := by
  have ht := either (team μ n hh) S
    (fun a i => ¬Quiet i (a.1.take k)) (fun a i => ¬Cooled μ D₀ a.1 i) hr
  simp only [not_not] at ht
  apply ht
  · intro T hT
    apply (many _ hz (F:=fun a i => bet z i (a.1.take k)) (fun a i => bet_nn hz.le _ _)
      (fun a ha i hi => bet_large hz.le (ha i hi))
      (bets_avg hm hh (sub ha hT) hz.le hk)).trans
    exact pow_le_pow_left₀ (by positivity) he _
  intro T hT
  apply (many _ (exp_pos (D₀/16:ℝ)) (F:=fun a i => boost μ (ball i D₀) a.1.reverse i)
    (fun a i => boost_nn ..)
    (fun a ha i hi => le_of_not_gt (ha i hi))
    (joint hm hh (sub ha hT) n)).trans
  exact pow_le_pow_left₀ (by positivity) hf _

end Dyson.Alarm
