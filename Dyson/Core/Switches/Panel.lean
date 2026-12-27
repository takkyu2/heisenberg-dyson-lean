module
public import Dyson.Core.Switches.Bits

@[expose] public section
noncomputable section
namespace Dyson.Core.Switches
open Finset Matrix Function HalfPlane Network PortsMix Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {q r : ι → ℝ} {i j : ι} {A B D S : Finset ι} {p a b c z K R : ℝ}
variable {x y : ι → Bool} {f g W : (ι → Bool) → ℝ}

def endsAt (l r : ι → α) (i : ι) : Finset α := {l i,r i}

structure Panel (α ι : Type) [DecidableEq α] [DecidableEq ι] where
  l : ι → α
  r : ι → α
  wire : Bits ι → Equiv.Perm α
  shape : ∀ i j, i ≠ j → Disjoint (endsAt l r i) (endsAt l r j)
  act : ∀ i x, wire (toggle i x) = wire x * Equiv.swap (l i) (r i)

def state (E : Panel α ι) (q : ι → ℝ) (σ : Equiv.Perm α) :
    ℝ := avg q fun x => if E.wire x = σ then 1 else 0

variable (E : Panel α ι)

theorem state_nonneg (hq : Proper q) (σ : Equiv.Perm α) : 0 ≤ state E q σ :=
  (avg_const q 0).ge.trans (avg_mono hq fun x => by split <;> simp)

theorem state_sum (q : ι → ℝ) (F : Equiv.Perm α → ℝ) :
    ∑ σ, state E q σ*F σ = avg q (fun x => F (E.wire x)) := by
  simp only [state,avg,Finset.sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp only [← Finset.mul_sum,Fintype.sum_ite_eq]

theorem state_total (q : ι → ℝ) : ∑ σ, state E q σ = 1 := by
  simpa only [mul_one,avg_const] using state_sum E q (fun _ => 1)

theorem state_symbol (q : ι → ℝ) (y : α ⊕ α → ℂ) :
    symbol (state E q) y = ∑ x, (prior q x:ℂ)*wires (E.wire x) y := by
  simp only [symbol,state,avg,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,Finset.sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp only [← Finset.mul_sum,Fintype.sum_ite_eq]

theorem wires_swap (σ : Equiv.Perm α) (u v : α) (y : α ⊕ α → ℂ) :
    wires (σ * Equiv.swap u v) y =
      wires σ (y ∘ Equiv.swap (.inl u) (.inl v)) := by
  refine Fintype.prod_equiv (Equiv.swap u v) _ _ fun x => ?_
  have he (i) : Equiv.swap (Sum.inl u : α ⊕ α) (Sum.inl v) (Sum.inl i) =
      Sum.inl (Equiv.swap u v i) := by
        by_cases h : i=u <;> by_cases k : i=v <;> simp [Equiv.swap_apply_def,h,k]
  simp [line,he,Equiv.swap_apply_of_ne_of_ne]

theorem state_step (q : ι → ℝ) (i : ι) (p : ℝ) :
    symbol (state E (update q i p)) =
      shuffle (symbol (state E (update q i 0))) (.inl (E.l i)) (.inl (E.r i)) p := by
  have he (σ) : state E (update q i p) σ =
      (1-p) * state E (update q i 0) σ +
      p * state E (update q i 0) (σ * Equiv.swap (E.l i) (E.r i)) := by
    unfold state
    rw [split_avg,split_avg q i 0,split_avg q i 0]
    have hh x : E.wire (sub i true x) = E.wire (sub i false x) * Equiv.swap (E.l i) (E.r i) := by
      rw [← E.act];simp [toggle,sub]
    have ha (a : Equiv.Perm α) : a * Equiv.swap (E.l i) (E.r i) = σ ↔
        a = σ * Equiv.swap (E.l i) (E.r i) := by
      simpa using (mul_inv_eq_iff_eq_mul (a:=a) (b:=Equiv.swap (E.l i) (E.r i)) (c:=σ))
    simp [hh,ha]
  funext y
  simp only [shuffle,HalfPlane.mix,symbol,he,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  congr 2
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (E.l i) (E.r i))) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight]
  rw [← wires_swap,mul_assoc,Equiv.swap_mul_self,mul_one]

theorem stable_state (hq : Proper q) : Stable (symbol (state E q)) := by
  suffices ∀ D : Finset ι, Stable (symbol (state E (fun i => if i ∈ D then q i else 0))) by
    simpa using this univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    have he : symbol (state E (fun _ => 0)) = wires (E.wire (fun _ => false)) := by
      funext y
      rw [state_symbol,Fintype.sum_eq_single (fun _ => false)]
      · simp [prior,bit]
      intro x hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have hh : prior (fun _ => 0) x = 0 :=
        prod_eq_zero (mem_univ i) (by cases hv : x i <;> simp_all [bit])
      simp [hh]
    simpa only [notMem_empty,ite_false,he] using wires_stable (E.wire (fun _ => false))
  | @insert i D hi ih =>
    let r (j : ι) := if j ∈ D then q j else 0
    have he : (fun j => if j ∈ insert i D then q j else 0) = update r i (q i) := by
      funext j;by_cases hj : j=i <;> simp [hj,r]
    have hg : update r i 0 = r := by
      simpa [r,hi] using (update_eq_self i r)
    rw [he,state_step,hg]
    exact ih.shuffle _ _ (hq i)

end Dyson.Core.Switches
