module
public import Dyson.Information.Entropy

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

variable {g : Site L → Tick L → ℝ} {w₀ : Tick L → ℝ} {b₀ : ℝ}
def unitCost (μ : Mesh L) := vol L*err L*μ.d^2

def Sparse (g : Site L → Tick L → ℝ) :=
  ∀ a : Edge L, ∃ i j, ∀ k, k ≠ i → k ≠ j → g k (some a) = g k none

theorem two (a : Edge L) (hs : Sparse g) (hg : ∀ i c, Small (g i c))
    (hp : ∀ c, 0 < w₀ c) (hb : 0 < b₀) :
    w₀ (some a) * (∑ i, (log (g i (some a))-log (g i none))) ≤
    2*rent (w₀ (some a)) b₀ + b₀*∑ i, (g i (some a)-g i none)/g i none := by
  obtain ⟨i,j,h⟩ := hs a
  let q := rent (w₀ (some a)) b₀
  have hq : 0 ≤ q := rent_nn (hp _) hb
  have he : 2*q = ∑ k, ((if i = k then q else 0)+(if j = k then q else 0)) := by
    simp [sum_add_distrib,two_mul]
  rw [he,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases hi : k=i
  · exact (charge_log (hp _) hb (hg k _).pos (hg k _).pos).trans (by
      rw [ite_eq_left hi.symm];gcongr;apply le_add_of_nonneg_right;split <;> first | assumption | rfl)
  by_cases hj : k=j
  · rw [ite_eq_left hj.symm,ite_eq_right (Ne.symm hi),zero_add];exact charge_log (hp (some a)) hb (hg k (some a)).pos (hg k none).pos
  simp [h k hi hj,Ne.symm hi,Ne.symm hj]

theorem atom_rent (μ : Mesh L) (hp : ∀ c, 0 < w₀ c) (hb : 0 < μ.atom w₀) :
    μ.d*(∑ a, rent (w₀ (some a)) (μ.atom w₀)) ≤
      μ.atom (fun c => w₀ c * log (w₀ c)) - μ.atom w₀ * log (μ.atom w₀) := by
  let F c := rent (w₀ c) (μ.atom w₀)
  have he : μ.atom F = μ.atom (fun c => w₀ c * log (w₀ c)) -
      μ.atom w₀ * log (μ.atom w₀) := by
    unfold F rent
    simp only [mul_sub,Avg.add,Avg.sub,Avg.mul,Avg.const];ring
  rw [← he]
  change _ ≤ μ.pull F
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr μ.one) (rent_nn (hp none) hb))

theorem sum_cost (μ : Mesh L) (hg : ∀ i c, Small (g i c)) :
    μ.d*(∑ a, ∑ i, (g i (some a)-g i none)/g i none) + (∑ i, log (g i none)) ≤
      (∑ i, log (μ.atom (g i))) + unitCost μ := by
  rw [sum_comm,Finset.mul_sum,← sum_add_distrib]
  have he : unitCost μ = ∑ _ : Site L, err L*μ.d^2 := by
    rw [unitCost,vol,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  rw [he,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [atom_cost μ (g i) (hg i)]

def account (u : ℝ) (f : Site L → ℝ) := u * ((∑ i, log (f i)) - 2*log u)

theorem transaction (μ : Mesh L) (hp : ∀ c, 0 < w₀ c) (hb : 0 < μ.atom w₀)
    (hs : Sparse g) (hg : ∀ i c, Small (g i c)) :
    μ.atom (fun c => account (w₀ c) (fun i => g i c)) ≤
      account (μ.atom w₀) (fun i => μ.atom (g i)) + μ.atom w₀ * unitCost μ := by
  let H c := ∑ i, (log (g i c)-log (g i none))
  let R := μ.atom w₀
  have he : μ.atom (fun c => w₀ c*H c) ≤
      2*(μ.atom (fun c => w₀ c * log (w₀ c)) - R * log R) +
        R*μ.d*(∑ a, ∑ i, (g i (some a)-g i none)/g i none) := by
    have h₀ : H none = 0 := by simp [H]
    rw [Mesh.expand μ (fun c => w₀ c * H c)]
    simp only [h₀,mul_zero,sub_zero,zero_add]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ)
      (fun a _ => two a hs hg hp hb)) μ.nn)
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    unfold R
    linarith only [atom_rent μ hp hb]
  have ht (c : Tick L) :
      account (w₀ c) (fun i => g i c) = w₀ c*H c + w₀ c*(∑ i, log (g i none)) -
        2*(w₀ c * log (w₀ c)) := by unfold account H;rw [sum_sub_distrib];ring
  simp only [ht,Avg.add,Avg.sub,Avg.scale,Avg.mul]
  rw [account]
  unfold R at he
  linarith only [he,mul_le_mul_of_nonneg_left (sum_cost μ hg) hb.le]

end Dyson.Information
