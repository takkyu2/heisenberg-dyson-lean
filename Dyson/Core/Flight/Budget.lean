module
public import Dyson.Core.Flight.Scalar

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


def Moments (K X Y : M α) := ∀ i j, Positive (K i j) (X i j) (Y i j)

def Expense (K X Y : M α) (f : α → ℝ) := ∀ i t,
  (∑ j, par (K i j) (X i j) (Y i j) t) ≤ t^2+f i

structure Ticket (K X Y : M α) (f : α → ℝ) : Prop where
  hm : Moments K X Y
  forward : Submarkov K
  backward : Submarkov Kᵀ
  expense : Expense K X Y f

theorem Moments.mul (h : Moments K X Y) (k : Moments P U W) :
    Moments (K*P) (X*P+K*U) (Y*P+(2:ℝ) • (X*U)+K*W) := by
  intro i j
  simpa only [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,add_mul,
    two_mul,sum_add_distrib,mul_add] using positive_sum fun l => (h i l).chain (k l j)

theorem Moments.shift (h : Moments K X Y) (i j : α) (t : ℝ) :
    Positive (K i j) (X i j+t*K i j) (par (K i j) (X i j) (Y i j) t) := by
  refine ⟨(h _ _).mass,(h _ _).par_nonneg _,?_⟩
  unfold par; nlinarith [(h i j).sq]

theorem Expense.compose (h : Expense P U W g) (hp : Submarkov P)
    (ha : Positive a b c) (t : ℝ) (j : α) :
    (∑ l, par (a*P j l) (b*P j l + a*U j l)
       (c*P j l + 2*b*U j l + a*W j l) t) ≤ par a b c t + a*g j := by
  have ht : Positive a (b+t*a) (par a b c t) := by
    refine ⟨ha.mass,ha.par_nonneg _,?_⟩
    unfold par; nlinarith [ha.sq]
  have hx := ht.linear (sub_nonpos.mpr (hp.total j)) (v := ∑ l, U j l)
    (w := (∑ l, W j l) - g j) (fun u => by
      have hu := h j u
      simp only [par,sum_add_distrib,← Finset.mul_sum] at hu
      unfold par; linarith)
  simp only [par,sum_add_distrib,← Finset.mul_sum] at *
  linarith

theorem Ticket.chain (h : Ticket K X Y f) (k : Ticket P U W g) :
    Ticket (K*P) (X*P+K*U) (Y*P+(2:ℝ) • (X*U)+K*W) (f+K *ᵥ g) := by
  refine ⟨h.hm.mul k.hm,h.forward.mul k.forward,by rw [transpose_mul];exact k.backward.mul h.backward,?_⟩
  intro i t
  have hs := sum_le_sum (s := univ) fun j _ =>
    k.expense.compose k.forward (h.hm i j) t j
  rw [sum_comm,sum_add_distrib] at hs
  have hh := (h.expense i t)
  have he := hs.trans (add_le_add_left hh _)
  rw [Pi.add_apply,← add_assoc]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mulVec,
    dotProduct,par,sum_add_distrib,← Finset.mul_sum,mul_assoc] at he ⊢
  exact he

theorem Expense.used (h : Expense K X Y f) (i : α) : ∑ j, Y i j ≤ f i := by
  simpa [par] using h i 0

theorem Ticket.nonneg (h : Ticket K X Y f) (i : α) : 0 ≤ f i :=
  (sum_nonneg fun j _ => (h.hm i j).cost).trans (h.expense.used i)

theorem Ticket.total (h : Ticket K X Y f) (k : Ticket P U W g) :
    ∑ i, (f+K *ᵥ g) i ≤ (∑ i, f i) + ∑ i, g i := by
  simp only [Pi.add_apply,sum_add_distrib]
  exact add_le_add le_rfl (Submarkov.sum h.backward k.nonneg)

end Dyson.Core.Flight
