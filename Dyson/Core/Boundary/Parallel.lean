module
public import Dyson.Core.Boundary.Inputs

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ ι κ ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ξ] [DecidableEq ξ] {n m k : ℕ} {s h p : ℝ}
variable {a : α ⊕ β ≃ γ} {b : ι ⊕ κ ≃ ξ} {σ : ι → Equiv.Perm α}
variable {τ : κ → Equiv.Perm β} {υ : ξ → Equiv.Perm γ}

structure Split (a : α ⊕ β ≃ γ) (b : ι ⊕ κ ≃ ξ)
    (σ : ι → Equiv.Perm α) (τ : κ → Equiv.Perm β) (υ : ξ → Equiv.Perm γ) : Prop where
  left : ∀ i, υ (b (.inl i)) = join a (σ i) 1
  right : ∀ i, υ (b (.inr i)) = join a 1 (τ i)

def parallel (a : α ⊕ β ≃ γ) (b : ι ⊕ κ ≃ ξ)
    (σ : ι → Equiv.Perm α) (τ : κ → Equiv.Perm β) (x : Bits ξ) :=
  join a (serial σ (fun i => x (b (.inl i)))) (serial τ (fun i => x (b (.inr i))))

theorem lit_iff {i j : ι} : lit i j = true ↔ j=i := by
  by_cases hj : j=i
  · simp [hj,lit]
  simp [lit,sub_other hj,hj,off]

theorem Split.day (H : Split a b σ τ υ) : Day (parallel a b σ τ) υ := by
  have ha := serial_day σ
  have hb := serial_day τ
  constructor
  · change join a (serial σ off) (serial τ off) = 1
    rw [ha.quiet,hb.quiet,join_one]
  intro i
  obtain ⟨i|i,rfl⟩ := b.surjective i
  · have h1 : (fun j => lit (b (.inl i)) (b (.inl j))) = lit i := by
      funext j; rw [Bool.eq_iff_iff];simp [lit_iff]
    have h2 : (fun j => lit (b (.inl i)) (b (.inr j))) = off := by
      funext j; rw [Bool.eq_iff_iff];simp [lit_iff,off]
    rw [parallel,h1,h2,ha.single,hb.quiet,H.left]
  have h1 : (fun j => lit (b (.inr i)) (b (.inl j))) = off := by
    funext j; rw [Bool.eq_iff_iff];simp [lit_iff,off]
  have h2 : (fun j => lit (b (.inr i)) (b (.inr j))) = lit i := by
    funext j; rw [Bool.eq_iff_iff];simp [lit_iff]
  rw [parallel,h1,h2,ha.quiet,hb.single,H.right]

theorem both_end (a : α ⊕ β ≃ γ) (b : ι ⊕ κ ≃ ξ)
    (σ : ι → Equiv.Perm α) (τ : κ → Equiv.Perm β) (x : Sheet ι n) (y : Sheet κ n) :
    endMap (parallel a b σ τ) (both b (x,y)) =
      join a (endMap (serial σ) x) (endMap (serial τ) y) := by
  unfold endMap
  suffices ∀ j ≤ n,
      partialRun (fun i => parallel a b σ τ (Layer.row (both b (x,y)) i)) j =
      join a (partialRun (fun i => serial σ (Layer.row x i)) j)
        (partialRun (fun i => serial τ (Layer.row y i)) j) from this n le_rfl
  intro j hj
  induction j with
  | zero => simp [partialRun]
  | succ j ih =>
    simp only [partialRun,dite_eq_left (show j<n from hj),ih (by omega)]
    rw [parallel,join_mul]
    simp only [Layer.row,both_left,both_right];rfl

theorem Split.raw (H : Split a b σ τ υ) (s h : ℝ) (F : Signals k ι → ℝ) :
    poisson s υ (fun u => phase h u.1 * F (pull (fun e => b (.inl e)) u.2)) =
      poisson s σ (fun u => phase h u.1 * F u.2) *
      poisson s τ (fun u : Memory β κ k => phase h u.1) := by
  apply tendsto_nhds_unique (poisson_limit H.day s _)
  apply ((poisson_limit (serial_day σ) s (fun u => phase h u.1 * F u.2)).mul
    (poisson_limit (serial_day τ) s (fun u : Memory β κ k => phase h u.1))).congr
  intro m
  symm
  apply both_avg b
  intro x y
  simp only [both_end,phase_join,both_record]
  ring

theorem Split.isolate [NeZero k] (H : Split a b σ τ υ) (hs : 0 ≤ s) (h : ℝ)
    (F : Signals k ι → ℝ) :
    expectation υ s h (fun u => F (pull (fun i => b (.inl i)) u)) = expectation σ s h F := by
  have he := H.raw s h (fun _ : Signals k ι => 1)
  simp only [mul_one] at he
  unfold expectation
  rw [H.raw,he,mul_div_mul_right _ _ (poisson_pos τ hs h).ne']

end Dyson.Core.Boundary
