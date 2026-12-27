module
public import Dyson.Core.ReturnEnergy

/-! One complete layer of independent Bernoulli killing. Deterministic
hard pins elsewhere only reduce the return matrix. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset

variable {α : Type} [Fintype α] [DecidableEq α]

theorem kill_row (x : α) (q : ℝ) (K : M α) (i j : α) :
    ((Gate.pin x q).kernel * K) i j = if i = x then (1-q)*K i j else K i j := by
  rw [Gate.kernel, blend, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  by_cases h : i = x
  · simp [kill, h]
  · simp [kill, h]; ring

theorem kills_kernel (z : ℝ) (l : List α) (hl : l.Nodup) (i j : α) :
    kernel (l.map (fun x => Gate.pin x (1-z))) i j =
      (if i ∈ l then z else 1)*(1 : M α) i j := by
  induction l with
  | nil => simp [kernel]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    by_cases h : i = x
    · subst i; simp [kernel,kill_row,ih hl,hx]
    · simp [kernel,kill_row,ih hl,h]

def thin (α : Type) [Fintype α] [DecidableEq α] (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Layer α :=
  Layer.gates (Finset.univ.toList.map (fun x => Gate.pin x (1-z))) (by
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨sub_nonneg.mpr hz.2.le, sub_le_self _ hz.1⟩)

theorem thin_kernel {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (thin α z hz).kernel = z • (1 : M α) := by
  ext i j
  change kernel _ _ _ = _
  rw [kills_kernel z _ Finset.univ.nodup_toList]
  simp

omit [Fintype α] in
theorem below_kill (i : α) : Below (kill i) 1 := by
  intro j k
  simp only [kill,Matrix.diagonal_apply, Matrix.one_apply, Set.mem_Icc]
  split_ifs <;> norm_num

theorem hard_pin (a : Layer α) {U : M α} (h : Below a.kernel U) (i : α) :
    Below (a.seq (.deterministic (kill i) (routing_kill i))).kernel U := by
  exact (show Below (a.kernel * kill i) U from by simpa using h.mul (below_kill i))

def circle (a b : Layer α) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :=
  (a.seq (thin α z hz)).seq b

theorem circle_kernel (a b : Layer α) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (circle a b hz).kernel = z • (a.kernel * b.kernel) := by
  change a.kernel * (thin α z hz).kernel * b.kernel = _
  rw [thin_kernel, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

/-- Compare the conditional expected fraction of test labels returning
with the unconditioned, one-particle killed Markov calculation. -/
theorem return_comparison {a b : Layer (D ⊕ I)} {A B : M (D ⊕ I)}
    (ha : Below a.kernel A) (hb : Below b.kernel B) (hA : Submarkov A) (hB : Submarkov B)
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (∑ i, ∑ j, conditioned (circle a b hz) (fun X => first X i j)) ≤
      returnMass (z • (A*B)) := by
  have he : Below (circle a b hz).kernel (z • (A*B)) := by
    rw [circle_kernel]
    exact (ha.mul hb).scale hz.1
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => conditioned_le hz he (hA.mul hB) i j

end Dyson.Core.Network
