module
public import Dyson.Core.Conduct.Loss

@[expose] public section
noncomputable section
namespace Dyson.Core.Conduct
open Finset Matrix Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Enclosure (Link Graph network edge Spans origin neighbor)
open Extension (Band arrow stop cut diff fourth)
open Tie (smooth)
open Shelves (Well Width Booked)
open Dilute (Bracket)
open Probe (ahead prob)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {m k j N : ℕ} {s τ C ε : ℝ}
variable {M : Model} {a : Root M} {u v w : Point} {G : Graph}
variable {F D : Root M → ℝ}

theorem adjacent (a : Root M) (u v : Point) :
    edge u v M a * |height a v-height a u| ≤ loss (a.shift u) := by
  change M.Fresh (fun y => Ledger.one ((a.shift u).D y = v-u)) * _ ≤ _
  rw [← Avg.mul]
  apply M.Fresh.mono
  intro y
  by_cases h : (a.shift u).D y = v-u
  · rw [step_height a u v y h];simp [Ledger.one,h]
  · simp [Ledger.one,h]

theorem path_length (G : Graph) (u v : Point) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : Point → ℝ, ∀ d : ℝ, 0 ≤ d →
      (∀ i ∈ G, |f i.2-f i.1| ≤ d) → Link G u v → |f v-f u| ≤ c*d := by
  by_cases h : Link G u v
  · suffices ∃ c : ℝ, 0 ≤ c ∧ ∀ f : Point → ℝ, ∀ d : ℝ, 0 ≤ d →
        (∀ i ∈ G, |f i.2-f i.1| ≤ d) → |f v-f u| ≤ c*d by
      obtain ⟨c,hc,hg⟩ := this
      exact ⟨c,hc,fun f d hd hi _ => hg f d hd hi⟩
    induction h with
    | rel u v he => exact ⟨1,zero_le_one,fun _ _ _ hi => by simpa using hi (u,v) he⟩
    | refl u => exact ⟨0,le_rfl,fun _ _ _ _ => by simp⟩
    | symm u v _ ih =>
      obtain ⟨c,hc,hg⟩ := ih
      exact ⟨c,hc,fun f d hd hi => by rw [abs_sub_comm];exact hg f d hd hi⟩
    | trans u v w _ _ hi hj =>
      obtain ⟨c,hc,ha⟩ := hi
      obtain ⟨b,hb,hg⟩ := hj
      exact ⟨b+c,add_nonneg hb hc,fun f d hd h => by
        rw [add_mul]
        exact (abs_sub_le _ (f v) _).trans (add_le_add (hg f d hd h) (ha f d hd h))⟩
  · exact ⟨0,le_rfl,fun _ _ _ _ h' => False.elim (h h')⟩

theorem uniform_length (N : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : Point → ℝ, ∀ d : ℝ, 0 ≤ d →
    ∀ {G : Graph}, G ⊆ (cube 0 N ×ˢ cube 0 N) →
    ∀ {u v}, near 0 u N → near 0 v N → Link G u v →
    (∀ i ∈ G, |f i.2-f i.1| ≤ d) → |f v-f u| ≤ c*d := by
  choose c hc hp using path_length
  let S := cube 0 N ×ˢ cube 0 N
  refine ⟨∑ e ∈ S.powerset ×ˢ S, c e.1 e.2.1 e.2.2,
    sum_nonneg (fun _ _ => hc ..),?_⟩
  intro f d hd G hG u v hu hv hl hi
  apply (hp G u v f d hd hi hl).trans
  apply mul_le_mul_of_nonneg_right _ hd
  have hm : (G,(u,v)) ∈ S.powerset ×ˢ S :=
    mem_product.mpr ⟨mem_powerset.mpr hG,mem_product.mpr ⟨mem_cube.mpr hu,mem_cube.mpr hv⟩⟩
  exact single_le_sum (f:=fun e => c e.1 e.2.1 e.2.2) (fun _ _ => hc ..) hm

end Dyson.Core.Conduct
