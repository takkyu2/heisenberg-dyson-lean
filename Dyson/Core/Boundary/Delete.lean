module
public import Dyson.Core.Layer.Tail

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {D : Finset ι}

def hide (D : Finset ι) (x : Bits ι) : Bits ι := fun i => if i ∈ D then false else x i
def lower (D : Finset ι) (q : ι → ℝ) : ι → ℝ := fun i => if i ∈ D then 0 else q i
def purge (D : Finset ι) (u : Signals k ι) := u.filter fun z => z.2 ∉ D
def mute (D : Finset ι) (σ : ι → Equiv.Perm α) (i : ι) := if i ∈ D then 1 else σ i

theorem lower_avg (D : Finset ι) (q : ι → ℝ) (f : Bits ι → ℝ) :
    avg (lower D q) f = avg q (fun x => f (hide D x)) := by
  induction D using Finset.induction_on generalizing f with
  | empty =>
    rw [show lower ∅ q = q by funext i;simp [lower]]
    simp [show ∀ x : Bits ι, hide ∅ x = x by intro x; funext i; simp [hide]]
  | @insert i D hi ih =>
    have he : lower (insert i D) q = update (lower D q) i 0 := by
      funext j
      by_cases hj : j=i
      · simp [lower,hj]
      rw [update_of_ne hj];simp [lower,hj]
    have hh (x : Bits ι) : hide (insert i D) x = Switches.sub i false (hide D x) := by
      funext j
      by_cases hj : j=i
      · simp [hide,hj]
      rw [sub_other hj];simp [hide,hj]
    rw [he,Switches.first,ih]
    simp_rw [hh]

theorem masked {ρ : Bits ι → Equiv.Perm α} {σ : ι → Equiv.Perm α}
    (hD : Day ρ σ) (D : Finset ι) : Day (ρ ∘ hide D) (mute D σ) := by
  constructor
  · rw [Function.comp_apply,show hide D off = off from funext fun j => by simp [hide,off]]
    exact hD.quiet
  intro i
  by_cases hi : i ∈ D
  · have he : hide D (lit i) = off := by
      funext j
      by_cases hj : j=i
      · simp [hide,hj,hi,off]
      simp [hide,lit,sub_other hj,off]
    simp [he,hD.quiet,mute,hi]
  have he : hide D (lit i) = lit i := by
    funext j
    by_cases hj : j=i
    · simp [hide,hj,hi]
    simp [hide,lit,sub_other hj,off]
  simp [he,hD.single,mute,hi]

theorem hidden_end (ρ : Bits ι → Equiv.Perm α) (D : Finset ι) (x : Sheet ι n) :
    endMap ρ (hide (span n D) x) = endMap (ρ ∘ hide D) x := by
  have he (i : Fin n) : row (hide (span n D) x) i = hide D (row x i) := by
    funext j; simp [hide,Layer.row]
  simp only [endMap,he,Function.comp_apply]

theorem hidden_record (D : Finset ι) (x : Sheet ι (k*m)) :
    record (hide (span (k*m) D) x) = purge D (record x) := by
  apply Finset.ext
  intro z
  rw [purge,mem_filter,mem_record,mem_record]
  by_cases h : z.2 ∈ D <;> simp [hide,h]

theorem lower_cost (D : Finset ι) (hp : 0 ≤ p) :
    distance (fun _ => p) (lower D (fun _ => p)) = D.card * p := by
  unfold distance
  have he i : |lower D (fun _ => p) i - p| = if i ∈ D then p else 0 := by
    by_cases h : i ∈ D <;> simp [lower,h,abs_of_nonneg hp]
  simp [he]

theorem lower_limited (D : Finset ι) (hp : 0 ≤ p) :
    Limited p (lower D (fun _ => p)) := by
  intro i; left;by_cases h : i ∈ D <;> simp [lower,h,hp]

end Dyson.Core.Boundary
