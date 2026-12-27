module
public import Dyson.Core.PortsMix.Sew

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}
variable {ρ : α → ℝ} {μ : Equiv.Perm α → ℝ} {σ τ δ : Equiv.Perm α} {m : Sample α}

structure Toll (ρ : α → ℝ) (σ : Equiv.Perm α) (D : M α) : Prop where
  pos : ∀ i j, 0 < D i j
  sweep : ∀ i, ρ (σ i) ≤ D i (σ i)
  advance : ∀ i j, ρ (σ i)*D (σ i) j ≤ D i j

def fare (ρ : α → ℝ) (σ : Equiv.Perm α) (P T : Finset α) :=
  pay ρ ((trail σ P T).image σ)

theorem pay_pos (hp : ∀ i, 0 < ρ i) (V : Finset α) : 0 < pay ρ V :=
  prod_pos fun i _ => hp i

theorem pay_mono (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1) (h : T ⊆ V) : pay ρ V ≤ pay ρ T :=
  by
    rw [pay,pay,← prod_sdiff h]
    apply mul_le_of_le_one_left (prod_pos fun _ _ => (hp _).1).le
    simpa using prod_le_prod₀ (s:=V \ T) (fun i _ => (hp i).1.le) (fun i _ => (hp i).2)

theorem pay_le (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1) (V : Finset α) : pay ρ V ≤ 1 := by
  simpa [pay] using pay_mono hp (empty_subset V)

theorem trail_ends (hi : i ∈ P) (he : HalfPlane.Arc σ P i j) :
    (trail σ P {i}).image σ = insert j ((trail σ P {i}).erase i) ∧
      i ∈ trail σ P {i} ∧ j ∉ (trail σ P {i}).erase i := by
  have h := agrees_trail σ (singleton_subset_iff.mpr hi)
  have hj := (mem_inter.mp he).1
  have hc : P ∩ (trail σ P {i}).image σ = {j} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr he) ?_).symm
    rw [reached_card σ (singleton_subset_iff.mpr hi),card_singleton,card_singleton]
  refine ⟨?_,(h.pin hi).mpr (mem_singleton_self _),?_⟩
  · ext x
    by_cases hx : x ∈ P
    · have hg : x ∈ (trail σ P {i}).image σ ↔ x = j := by
        have := congrArg (fun T => x ∈ T) hc
        simpa [hx] using this
      simp [hg,h.pin hx]
    have hx' : x ≠ i := ne_of_mem_of_not_mem hi hx |>.symm
    have hx'' : x ≠ j := ne_of_mem_of_not_mem hj hx |>.symm
    rw [in_image]
    simp only [mem_insert,mem_erase,hx',hx'',h.free hx];tauto
  simp [h.pin hj]

theorem Toll.arc {H : M α} (h : Toll ρ σ H)
    (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1) (hi : i ∈ P)
    (he : HalfPlane.Arc σ P i j) : fare ρ σ P {i} ≤ H i j := by
  obtain ⟨he,hi',hj'⟩ := trail_ends hi he
  let S := trail σ P {i}
  let f (x : α) := if x=j then 1 else H x j
  have hf : ∀ x, 0 < f x := fun x => by unfold f;split;exact zero_lt_one;exact h.pos _ _
  have hg : (∏ x ∈ S, ρ (σ x)*f (σ x)) ≤ ∏ x ∈ S, H x j := by
    apply prod_le_prod₀ (fun x _ => mul_nonneg (hp _).1.le (hf _).le)
    intro x _
    unfold f
    split
    next hh => rw [mul_one,← hh];exact h.sweep x
    exact h.advance _ _
  rw [prod_mul_distrib,← prod_image σ.injective.injOn,← prod_image σ.injective.injOn,
    show S.image σ = _ from he,prod_insert hj',prod_insert hj',
    ← mul_prod_erase S (fun x => H x j) hi'] at hg
  have hx : ∏ x ∈ S.erase i, f x = ∏ x ∈ S.erase i, H x j :=
    prod_congr rfl fun x hx => ite_eq_right (ne_of_mem_of_not_mem hx hj')
  rw [hx,show f j = 1 by simp [f],one_mul] at hg
  rw [fare,pay,he,prod_insert hj']
  exact le_of_mul_le_mul_right hg (prod_pos fun _ _ => h.pos _ _)

theorem fare_toll {H : M α} (h : Toll ρ σ H)
    (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1) (ht : T ⊆ P) (hi : i ∈ T)
    (he : HalfPlane.Arc σ P i j) : fare ρ σ P T ≤ H i j := by
  have hf : trail σ P {i} ⊆ trail σ P T := by
    intro x hx
    rw [mem_trail] at hx ⊢
    induction hx with
    | start h => exact .start ((mem_singleton.mp h).symm ▸ hi)
    | step _ hh ih => exact .step ih hh
  exact (pay_mono hp (image_mono σ hf)).trans (h.arc hp (ht hi) he)

end Dyson.Core.PortsMix
