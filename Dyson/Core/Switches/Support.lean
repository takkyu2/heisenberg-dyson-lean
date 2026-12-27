module
public import Dyson.Core.Switches.Panel
public import Dyson.Core.Switches.Insertion

@[expose] public section
noncomputable section
namespace Dyson.Core.Switches
open Finset Matrix Function HalfPlane Network PortsMix Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {q r : ι → ℝ} {i j : ι} {A B D S : Finset ι} {p a b c z K R : ℝ}
variable {x y : ι → Bool} {f g W : (ι → Bool) → ℝ}
variable (E : Panel α ι)

def ports (i : ι) := endsAt E.l E.r i
def area (D : Finset ι) := D.biUnion (ports E)
def swap (i : ι) := Equiv.swap (E.l i) (E.r i)
theorem ports_size (i : ι) : (ports E i).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem ports_swap (i : ι) : Local (ports E i) (swap E i) := by
  intro x hx
  simp only [ports,endsAt,mem_insert,mem_singleton,not_or] at hx
  exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2

theorem area_size (D : Finset ι) : (area E D).card ≤ 2*D.card := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum (s:=D) (fun i _ => ports_size E i)

theorem apart (hi : i ∉ D) : Disjoint (ports E i) (area E D) := by
  rw [disjoint_left]
  intro x hx h
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (E.shape i j (ne_of_mem_of_not_mem hj hi).symm) hx he

theorem change (D : Finset ι) : ∃ δ, Local (area E D) δ ∧
    ∀ x, E.wire (reverseAt D x) = E.wire x * δ := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,.one _,fun x => by rw [reverse_empty,mul_one]⟩
  | @insert i D hi ih =>
    obtain ⟨δ,h,hδ⟩ := ih
    refine ⟨δ * swap E i,?_,fun x => ?_⟩
    · rw [area,biUnion_insert,union_comm]
      exact h.mul (ports_swap E _)
    rw [← reverse_more hi,E.act,hδ,mul_assoc];rfl

variable {σ : Equiv.Perm α} {H : M α}
theorem union_charge (_ha : ∀ i j, 0 ≤ H i j) (T : Finset α) (D : Finset ι) :
    toll H T (area E D) ≤ ∑ j ∈ D, toll H T (ports E j) := by
  unfold toll area reduce
  rw [sum_add_distrib,sum_comm (s:=D) (t:=T)]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  all_goals exact (sum_biUnion (s:=D) (t:=ports E) (fun i _ j _ => E.shape i j)).le

theorem sum_ports (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, ∑ x ∈ ports E i, f x ≤ ∑ x, f x := by
  rw [← sum_biUnion (f:=f) (s:=univ) (t:=ports E) (fun i _ j _ => E.shape i j)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf _

theorem path_budget (hz : z ∈ Set.Ico (0:ℝ) 1) (σ : Equiv.Perm α) (i : ι) :
    ∑ j, toll (flow z σ) (ports E i) (ports E j) ≤ 8/(1-z) := by
  have h := flow_toll hz σ
  unfold toll reduce
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=ports E i)]
  have he (j) : ∑ x ∈ ports E j, ∑ y ∈ ports E i, flow z σ x y =
      ∑ y ∈ ports E i, ∑ x ∈ ports E j, flow z σ x y := sum_comm
  simp_rw [he]
  rw [sum_comm (s:=univ) (t:=ports E i) (f:=fun j x => ∑ y ∈ ports E j, flow z σ y x)]
  rw [← sum_add_distrib]
  apply le_trans (b:=∑ _ ∈ ports E i, (2/(1-z) + 2/(1-z)))
  · exact sum_le_sum fun x _ => add_le_add
      ((sum_ports E _ (fun _ => (h.pos _ _).le)).trans (flow_row hz σ x))
      ((sum_ports E _ (fun _ => (h.pos _ _).le)).trans (flow_col hz σ x))
  rw [sum_const,nsmul_eq_mul]
  have ht := sub_pos.mpr hz.2
  have hc : ((ports E i).card:ℝ) ≤ 2 := by exact_mod_cast ports_size E i
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

end Dyson.Core.Switches
