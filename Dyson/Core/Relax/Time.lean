module
public import Dyson.Core.Turns.Estimate

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


def UnitMass (f : α → ℝ) := (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ 1

theorem UnitMass.next (hf : UnitMass f) (h : Submarkov K) (k : Submarkov Kᵀ) :
    UnitMass (K *ᵥ f) := ⟨Clear.pos h.nonneg hf.1,(Submarkov.sum k hf.1).trans hf.2⟩

theorem UnitMass.power (hf : UnitMass f) (h : Submarkov K) (k : Submarkov Kᵀ) (n : ℕ) :
    UnitMass ((K^n) *ᵥ f) :=
  hf.next (h.pow n) (by rw [transpose_pow]; exact k.pow n)

theorem UnitMass.norm (hf : UnitMass f) : norm2 f ≤ 1 := by
  apply le_trans _ hf.2
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hf.1 i)
    ((single_le_sum (fun j _ => hf.1 j) (mem_univ i)).trans hf.2)

def Relaxing (K : M α) (r a : ℝ) :=
  ∀ f, UnitMass f → r*(norm2 (K *ᵥ f)-a) ≤ norm2 f - norm2 (K *ᵥ f)

theorem relax_scalar (hr : 0 ≤ r) (hd : r ≤ 1) (hp : 0 ≤ t)
    (hu : r*(b-a) ≤ c-b) (hc : c ≤ a+t) :
    b ≤ a + exp (-(r/2))*t := by
  have hh : 1 ≤ (1+r)*exp (-(r/2)) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(r/2))) (by linarith : 0 ≤ 1+r)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+r by linarith)
  linarith [mul_le_mul_of_nonneg_right hh hp]

theorem Relaxing.iterate (h : Relaxing K r a) (hr : 0 ≤ r) (hd : r ≤ 1) (ha : 0 ≤ a)
    (hp : Submarkov K) (ht : Submarkov Kᵀ) (hf : UnitMass f) (n : ℕ) :
    norm2 (K^n *ᵥ f) ≤ a + exp (-(r/2)*n) := by
  induction n with
  | zero => simpa using (hf.norm.trans (le_add_of_nonneg_left ha))
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,Nat.cast_succ,mul_add,mul_one,add_comm _ (-(r/2)),exp_add]
    exact relax_scalar hr hd (exp_pos _).le (h _ (hf.power hp ht _)) ih

theorem col_unit (i : α) : UnitMass ((1:M α).col i) :=
  ⟨fun j => Clear.one j i,by simp [Matrix.one_apply]⟩

theorem Relaxing.col (h : Relaxing K r a) (hr : 0 ≤ r) (hd : r ≤ 1) (ha : 0 ≤ a)
    (hp : Submarkov K) (ht : Submarkov Kᵀ) (i : α) (n : ℕ) :
    norm2 ((K^n).col i) ≤ a + exp (-(r/2)*n) := by
  have he : K^n *ᵥ (1:M α).col i = (K^n).col i := by
    change (K^n * (1:M α)).col i = _;rw [Matrix.mul_one]
  rw [← he]
  exact h.iterate hr hd ha hp ht (col_unit i) n

end Dyson.Core.Relax
