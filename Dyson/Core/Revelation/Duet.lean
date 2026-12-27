module
public import Dyson.Core.Revelation.Draw

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def bet (a : Lift α) (z u : ℝ) (B D : Finset α) :=
  z^B.card * Real.exp (u*(shift a B-shift a D)) * vacancy a z u B

def duet (a : Lift α) (z u : ℝ) (f : Finset α → Finset α → ℝ) :=
  ∑ B ∈ domain a, ∑ D ∈ inside a B, bet a z u B D * f B D

theorem seed_prod (a : Lift α) (z u : ℝ) (S : Finset (Cycle a)) :
    ∏ c ∈ S, seed a z u c =
      z^((sites a S).card) * Real.exp (u * shift a (sites a S)) := by
  rw [sites_size,sites_shift]
  simp only [seed,prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]

theorem bet_eq (a : Lift α) (z u : ℝ) {T A : Finset (Cycle a)} (h : A ∈ (univ \ T).powerset) :
    bet a z u (sites a (T ∪ A)) (sites a T) =
      z^(sites a T).card * ticket (seed a z u) (univ \ T) A := by
  have hd : Disjoint T A := disjoint_right.mpr fun _ hi =>
    (mem_sdiff.mp (mem_powerset.mp h hi)).2
  rw [bet,vacancy_eq,ticket,seed_prod,sdiff_sdiff_left,
    sites_size,sites_size,sites_size,sites_shift,sites_shift,sites_shift,sum_union hd,sum_union hd,
    add_sub_cancel_left,pow_add]
  ring

theorem duet_eq (a : Lift α) (z u : ℝ) (f : Finset α → Finset α → ℝ) :
    duet a z u f =
      ∑ T, z^(sites a T).card * flip (seed a z u) (univ \ T)
        (fun A => f (sites a (T ∪ A)) (sites a T)) := by
  rw [duet,sum_closed]
  simp only [inside_sum]
  rw [decompose]
  refine sum_congr rfl fun _ _ => ?_
  rw [flip,Finset.mul_sum]
  exact sum_congr rfl fun _ hm => by rw [bet_eq a z u hm,mul_assoc]

theorem marginal (a : Lift α) (z u : ℝ) (f : Finset α → ℝ) :
    duet a z u (fun _ D => f D) = ∑ D ∈ domain a, z^D.card * f D := by
  rw [duet_eq,sum_closed]
  simp only [flip_const]

theorem forget (a : Lift α) (z : ℝ) (f : Finset α → ℝ) :
    duet a z 0 (fun B _ => f B) = ∑ B, part z (move a.perm) B * f B := by
  simp only [duet,bet,zero_mul,Real.exp_zero,mul_one,sum_const,nsmul_eq_mul,
    domain,sum_filter,part_vacancy,ite_mul,zero_mul,mul_assoc]

theorem vacancy_pos (a : Lift α) (hz : z ∈ Set.Icc (0:ℝ) 1) (h : Closed a B) :
    0 ≤ vacancy a z 0 B := by
  rw [← h.recover,vacancy_eq]
  simp only [seed,zero_mul,Real.exp_zero,mul_one]
  exact prod_nonneg fun _ _ => sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)

theorem duet_mono (a : Lift α) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {f g : Finset α → Finset α → ℝ} (h : ∀ B ∈ domain a, ∀ D ∈ inside a B, f B D ≤ g B D) :
    duet a z 0 f ≤ duet a z 0 g := by
  refine sum_le_sum fun B hB => sum_le_sum fun D hD =>
    mul_le_mul_of_nonneg_left (h B hB D hD) ?_
  have hv := vacancy_pos a hz (mem_filter.mp hB).2
  have := hz.1
  unfold bet; positivity

theorem Closed.diff (ha : Closed a B) (hb : Closed a D) : Closed a (B \ D) := by
  unfold Closed at *
  rw [Finset.image_sdiff _ _ a.perm.injective,ha,hb]

theorem inside_diff (hB : Closed a B) (hD : D ∈ inside a B) : B \ D ∈ inside a B := by
  simp only [inside,domain,mem_filter,mem_univ,true_and] at *
  exact ⟨hB.diff hD.1,sdiff_subset⟩

theorem inside_swap {R : Type} [AddCommMonoid R] (hB : Closed a B) (f : Finset α → R) :
    ∑ D ∈ inside a B, f (B \ D) = ∑ D ∈ inside a B, f D := by
  refine sum_bij (fun D _ => B \ D) (fun _ h => inside_diff hB h) ?_ ?_ (fun _ _ => rfl)
  · intro A hA C hC he
    rw [← Finset.sdiff_sdiff_eq_self (mem_filter.mp hA).2,he,Finset.sdiff_sdiff_eq_self (mem_filter.mp hC).2]
  intro D hD
  exact ⟨_,inside_diff hB hD,Finset.sdiff_sdiff_eq_self (mem_filter.mp hD).2⟩

theorem fair (a : Lift α) (z : ℝ) (f : Finset α → Finset α → ℝ) :
    duet a z 0 (fun B D => f B (B \ D)) = duet a z 0 f := by
  simp only [duet,bet,zero_mul,Real.exp_zero,mul_one,← Finset.mul_sum]
  exact sum_congr rfl fun _ h => by rw [inside_swap (mem_filter.mp h).2]

theorem shift_diff (h : D ∈ inside a B) : shift a (B \ D) = shift a B - shift a D := by
  unfold shift; rw [sum_sdiff_eq_sub (mem_filter.mp h).2]

end Dyson.Core.Revelation
