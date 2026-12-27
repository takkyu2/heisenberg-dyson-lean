module
public import Dyson.Core.Bypass
public import Dyson.Core.Submarkov

/-! Each site gets its own external port. The layer samples the swaps
independently, including the inactive ports. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

theorem swap_row (x y : D) (q : ℝ) (K : M D) (i j : D) :
    ((Gate.swap x y q).kernel * K) i j =
      (1-q)*K i j + q*K (Equiv.swap x y i) j := by
  rw [Gate.kernel, blend, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, route]

def pairGate (q : ℝ) (x : D) : Gate (D ⊕ D) := Gate.swap (.inl x) (.inr x) q

theorem pair_rows (q : ℝ) (l : List D) (hl : l.Nodup) (i : D) (j : D ⊕ D) :
    let K := kernel (l.map (pairGate q))
    let p := if i ∈ l then q else 0
    K (.inl i) j = (1-p)*(1 : M (D ⊕ D)) (.inl i) j + p*(1 : M (D ⊕ D)) (.inr i) j ∧
    K (.inr i) j = (1-p)*(1 : M (D ⊕ D)) (.inr i) j + p*(1 : M (D ⊕ D)) (.inl i) j := by
  induction l with
  | nil => simp [kernel]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    have ⟨ha,hb⟩ := ih hl
    by_cases h : i = x
    · subst x
      simp only [ite_eq_right hx, sub_zero, one_mul, zero_mul, add_zero] at ha hb
      simp [kernel, pairGate, swap_row, ha, hb]
    · have he : Equiv.swap (Sum.inl x) (Sum.inr x) (Sum.inl i) = Sum.inl i :=
        Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp)
      have hf : Equiv.swap (Sum.inl x) (Sum.inr x) (Sum.inr i) = Sum.inr i :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h])
      simp only [List.map_cons, kernel, pairGate, swap_row, he, hf, ← add_mul, sub_add_cancel,
        one_mul, List.mem_cons,h,false_or]
      exact ⟨ha,hb⟩

def pins (D : Type) [Fintype D] [DecidableEq D] (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Layer (D ⊕ D) :=
  Layer.gates (Finset.univ.toList.map (pairGate q)) (by
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact hq)

theorem pins_kernel (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (pins D q hq).kernel =
      fromBlocks ((1-q) • (1 : M D)) (q • (1 : M D)) (q • (1 : M D)) ((1-q) • (1 : M D)) := by
  ext i j
  have he (i : D) := pair_rows q Finset.univ.toList Finset.univ.nodup_toList i j
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true] at he
  change kernel _ _ _ = _
  cases i with
  | inl i =>
    rw [(he i).1]
    cases j <;> simp [Matrix.one_apply]
  | inr i =>
    rw [(he i).2]
    cases j <;> simp [Matrix.one_apply]

/-- Start with the pin layer, then traverse the unpinned network. -/
def pinCircle (a : Layer D) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : Layer (D ⊕ D) :=
  (pins D q hq).seq (a.bypass D)

theorem pinCircle_kernel (a : Layer D) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (pinCircle a q hq).kernel =
      fromBlocks ((1-q) • a.kernel) (q • (1 : M D))
        (q • a.kernel) ((1-q) • (1 : M D)) := by
  change (pins D q hq).kernel * bypass D a.kernel = _
  rw [pins_kernel, bypass, Matrix.fromBlocks_multiply]
  simp

end Dyson.Core.Network
