module
public import Dyson.Bloch.Gradient

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

variable {B : Finset (Site L)} {g : Site L → Site L → ℝ} {r t u : ℝ}

theorem sum_density_bound (B : Finset (Site L)) (hr : 0 ≤ r)
    (h : ∀ e, ∑ i, slope (g i) e ^ 2 ≤ r) (j : Site L) :
    ∑ i, Geometry.density B (g i) j ≤ 6*r := by
  have hh (e : Edge L) : ∑ i, edgeEnergy B (g i) e ≤ r := by
    by_cases he : e.1 ∉ B ∧ tip e ∉ B
    · simp only [edgeEnergy,he]; exact h e
    · simpa [edgeEnergy,he] using hr
  let f (x : Site L) := if x = j then r else 0
  have hf : ∑ x, f x = r := by simp [f]
  have he : ∑ e : Edge L, (f e.1 + f (tip e)) = 6*r := by
    rw [sum_add_distrib,sum_first,sum_tip,hf]; ring
  unfold Geometry.density
  rw [sum_comm,← he]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : e.1 = j <;> by_cases h2 : tip e = j <;>
    simp only [f,sum_add_distrib,h1,h2,↓reduceIte,sum_const_zero] <;> linarith [hh e]

theorem sum_shell (B : Finset (Site L)) (hr : 0 ≤ r)
    (h : ∀ e, ∑ i, slope (g i) e ^ 2 ≤ r) :
    ∑ i, shell B (g i) ≤ (missing B).card * (reroute*r) := by
  unfold shell
  rw [sum_comm]
  apply (sum_le_card_nsmul _ _ (reroute*r) ?_).trans_eq (nsmul_eq_mul _ _)
  intro e _
  rw [← Finset.mul_sum,area_exchange]
  refine (mul_le_mul_of_nonneg_left (area_mono 200 e.1 (sum_density_bound B hr h))
    (mul_nonneg two_pos.le (vol_pos _).le)).trans_eq ?_
  rw [area_const,reroute]; ring

def damage (B : Finset (Site L)) (r n : ℕ) := ∑ j, bad B j r n

theorem damage_pos (B : Finset (Site L)) (r n : ℕ) : 0 ≤ damage B r n :=
  sum_nonneg fun _ _ => bad_pos _ _ _ _

theorem sum_toll (a : Modes L) (h : Band t u) (B : Finset (Site L)) (n : ℕ)
    {U : RM (Site L)} (hu : Ortho U) :
    ∑ i, toll B n (U i) (smooth a t u (raised B (U i))) ≤
      30 * reroute * B.card * gradRate L t u + 12 * damage B 200 n := by
  let f := fun i => smooth a t u (raised B (U i))
  have he : ∀ e, ∑ i, slope (f i) e ^ 2 ≤ gradRate L t u := smooth_bound a h B hu
  have hm : ∑ i, removed B (f i) ≤ (missing B).card * gradRate L t u := by
    unfold removed
    rw [sum_comm]
    exact (sum_le_card_nsmul _ _ _ (fun e _ => he e)).trans_eq (nsmul_eq_mul _ _)
  unfold toll
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum]
  apply add_le_add _ (sum_fault B n hu)
  have hr := grad_pos h L
  have hp := zero_le_one.trans reroute_ge
  have hh := sum_shell B hr he
  change (∑ i, shell B (f i)) + 4*reroute * ∑ i, removed B (f i) ≤ _
  apply (add_le_add hh (mul_le_mul_of_nonneg_left hm (by positivity))).trans
  exact (le_of_eq (by ring)).trans
    (show 5*reroute*(missing B).card*gradRate L t u ≤ _ from
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (missing_size B) (by positivity : 0 ≤ 5*reroute)) hr).trans_eq
      (by ring))

def scar (L : ℕ) [NeZero L] (t u : ℝ) :=
  2*vol 120*torHeat L t + t*(30*reroute*gradRate L t u)

def static (B : Finset (Site L)) (t u : ℝ) (n : ℕ) :=
  (L:ℝ)^3 * (torHeat L t + Real.exp (-(chargeRate*u/2))) +
    B.card * scar L t u + 12*t*damage B 200 n

theorem scar_pos (h : Band t u) (L : ℕ) [NeZero L] : 0 ≤ scar L t u := by
  have := torHeat_pos L t; have := grad_pos h L; have := h.time
  have := vol_pos 120; have := zero_le_one.trans reroute_ge
  unfold scar; positivity

theorem static_pos (h : Band t u) (B : Finset (Site L)) (n : ℕ) : 0 ≤ static B t u n := by
  have := torHeat_pos L t; have := h.time; have := damage_pos B 200 n; have := scar_pos h L
  unfold static; positivity

theorem static_bound (h : Band t u) (B : Finset (Site L)) (n : ℕ)
    {U : RM (Site L)} (hu : Ortho U) :
    ∑ i, Real.exp (-(t * effort B (U i))) ≤ static B t u n := by
  let a := (modes_exist L).some
  apply (sum_le_sum fun i _ => unit_bound a h B n (f := U i) (hu.unit i)).trans
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,volume,
    nsmul_eq_mul,Nat.cast_pow]
  exact (add_le_add (add_le_add (sum_mass a t B hu) (mul_le_mul_of_nonneg_left
    (sum_toll a h B n hu) h.time.le)) le_rfl).trans_eq (by unfold static scar; ring)

end Dyson.Bloch
