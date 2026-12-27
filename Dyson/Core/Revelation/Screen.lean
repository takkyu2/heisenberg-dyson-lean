module
public import Dyson.Core.Revelation.Fair

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {u V : ℝ}
def screenCost (u : ℝ) (a : Lift α) (B : Finset α) :=
  if 2*u < B.card then full a B else 0

def aperture (u : ℝ) (B : Finset α) := window u B.card
def soft (a : Lift α) (u : ℝ) (T A : Finset (Cycle a)) := aperture u (sites a (T ∪ A))

theorem cap_eq (a : Lift α) (u : ℝ) {T A : Finset (Cycle a)} (hd : Disjoint T A) :
    soft a u T A = cap u (fun i => (length a i:ℝ)) (sites a T).card A := by
  simp only [soft,aperture,cap,mass,sites_size,sum_union hd,Nat.cast_add,Nat.cast_sum]

theorem retract_congr (d : ι → ℝ) {f g : Finset ι → ℝ} {S : Finset ι}
    (h : ∀ T ⊆ S, f T = g T) : retract d f S = retract d g S := by
  refine sum_congr rfl fun i _ => ?_
  rw [h S Subset.rfl,h _ (erase_subset i S)]

theorem soft_bound (a : Lift α) (hu : u ∈ Set.Icc 0 (Fintype.card α:ℝ)) (T A : Finset (Cycle a))
    (hd : Disjoint T A) :
    |div a (div a (soft a u)) T A| ≤
      32*(Fintype.card α:ℝ)^2*screenCost u a (sites a (T ∪ A)) := by
  let w := fun i => (length a i:ℝ)
  have he : mass w (sites a T).card A = (sites a (T ∪ A)).card := by
    simp only [mass,w,sites_size,sum_union hd,Nat.cast_add,Nat.cast_sum]
  have hh := combined (S := A) (w := w) (fun _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg (sites a T).card) hu (he.le.trans (Nat.cast_le.mpr (card_le_univ _)))
    (fun i => (displacement a i:ℝ))
  have hc : div a (div a (soft a u)) T A = _ :=
    retract_congr _ (fun S hS => retract_congr _ fun B hB =>
      cap_eq a u (hd.mono_right (hB.trans hS)))
  rw [hc,screenCost,full_sites]
  rw [he] at hh
  apply hh.trans
  have hl : load a A ≤ load a (T ∪ A) :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by split; exact hl; exact le_rfl) (by positivity)

theorem flip_bound (p : ι → ℝ) (U : Finset ι) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {f g : Finset ι → ℝ} (C : ℝ) (h : ∀ A ∈ U.powerset, |f A| ≤ C*g A) :
    |flip p U f| ≤ C * flip p U g := by
  rw [flip,flip,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A hA => ?_)
  rw [abs_mul,abs_of_nonneg (ticket_pos hp _ _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ hA) (ticket_pos hp _ _)

theorem seed_field (a : Lift α) (hz : z ∈ Set.Icc (0:ℝ) 1) (i : Cycle a) :
    seed a z 0 i ∈ Set.Icc (0:ℝ) 1 := by
  simp only [seed,zero_mul,Real.exp_zero,mul_one]
  exact ⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩

theorem screen_bound (a : Lift α) (hu : u ∈ Set.Icc 0 (Fintype.card α:ℝ))
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |iteratedDeriv 2 (fun t => duet a z t (fun B _ => aperture u B)) 0| ≤
      32*(Fintype.card α:ℝ)^2*duet a z 0 (fun B _ => screenCost u a B) := by
  have he : (fun t => duet a z t (fun B _ => aperture u B)) = flow a z (soft a u) :=
    funext fun _ => duet_eq _ _ _ _
  rw [he,flow_two,duet_eq,flow,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hz.1 _),mul_left_comm]
  refine mul_le_mul_of_nonneg_left (flip_bound _ _ (seed_field a hz) _ ?_) (pow_nonneg hz.1 _)
  exact fun A hA => soft_bound a hu T A
    (disjoint_right.mpr fun _ hi => (mem_sdiff.mp (mem_powerset.mp hA hi)).2)

end Dyson.Core.Revelation
