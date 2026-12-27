module
public import Dyson.Core.PortsMix.Decouple

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}

theorem pair_error {a b c d u v e T : ℝ}
    (hp : 0 ≤ e) (ht : 0 ≤ T) (hu : |u| ≤ e) (hc : |c| ≤ e) (hd : |d| ≤ e)
    (hx : |u*e-a*b| ≤ T*e) (hy : |v*e-c*d| ≤ T*e) :
    |u*v*e^2 - a*b*c*d| ≤ 2*T*e^3 := by
  rw [show u*v*e^2-a*b*c*d = u*e*(v*e-c*d)+(u*e-a*b)*(c*d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul u,abs_of_nonneg hp,abs_mul (u*e-_),abs_mul c]
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hu hp) hy (abs_nonneg _) (by positivity))
    (mul_le_mul hx (mul_le_mul hc hd (abs_nonneg _) hp) (by positivity) (by positivity))).trans
  exact le_of_eq (by ring)

theorem rectangle {a b c d u v x y e T : ℝ}
    (hp : 0 ≤ e) (ht : 0 ≤ T) (hu : |u| ≤ e) (_hv : |v| ≤ e) (hx : |x| ≤ e) (_hy : |y| ≤ e)
    (hc : |c| ≤ e) (hd : |d| ≤ e) (hb : |b| ≤ e)
    (h₁ : |u*e-a*b| ≤ T*e) (h₂ : |v*e-c*d| ≤ T*e)
    (h₃ : |x*e-a*d| ≤ T*e) (h₄ : |y*e-c*b| ≤ T*e) :
    |u*v-x*y| ≤ 4*T*e := by
  rcases hp.eq_or_lt with rfl|h
  · simp [abs_nonpos_iff.mp hu,abs_nonpos_iff.mp hx]
  have h₅ := pair_error hp ht hu hc hd h₁ h₂
  have h₆ := pair_error hp ht hx hc hb h₃ h₄
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  rw [← abs_of_pos (pow_pos h 2),← abs_mul,abs_of_pos (pow_pos h 2)]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₅).1,(abs_le.mp h₅).2,
    (abs_le.mp h₆).1,(abs_le.mp h₆).2])

theorem obs_le (hw : ∀ o, 0 ≤ w o) (X : Ω → Finset α) (A : Finset α) (F : Finset α → Prop) :
    |expect w (obs X A F)| ≤ ∑ o, w o := by
  rw [abs_of_nonneg (expect_nonneg hw (fun _ => by unfold obs;split <;> simp)),← expect_one w]
  exact expect_mono hw fun _ => by unfold obs;split <;> simp

theorem pair_le (hw : ∀ o, 0 ≤ w o) (X : Ω → Finset α) (A B : Finset α)
    (F G : Finset α → Prop) : |expect w (fun o => obs X A F o * obs X B G o)| ≤ ∑ o, w o := by
  have he (o) : obs X A F o * obs X B G o ∈ Set.Icc (0:ℝ) 1 := by
    unfold obs;split_ifs <;> norm_num
  rw [abs_of_nonneg (expect_nonneg hw (fun o => (he o).1)),← expect_one w]
  exact expect_mono hw fun o => (he o).2

def pair (w : Ω → ℝ) (X : Ω → Finset α) (A B : Finset α) (F G : Finset α → Prop) :=
  expect w (fun o => obs X A F o * obs X B G o)

theorem total_error (h : Stable (mark w X ∅)) (hw : ∀ o, 0 ≤ w o) (hd : Disjoint A B)
    {K : ℝ} (hn : (2:ℝ)^A.card ≤ K) (hk : (2:ℝ)^B.card ≤ K)
    (n k : ℕ) (F G H J : Finset α → Prop) :
    |pair w X A B F G * pair w X A B H J - pair w X A B F J * pair w X A B H G| ≤
      4*(3*K^2 * expect w (flag X A n B k)) * (∑ o, w o) := by
  have he : 0 ≤ expect w (flag X A n B k) := expect_nonneg hw fun _ => by unfold flag;split <;> simp
  have hh := separate h hw hd hn hk n k
  exact rectangle (sum_nonneg fun _ _ => hw _) (by positivity) (pair_le hw X A B F G)
    (pair_le hw X A B H J) (pair_le hw X A B F J) (pair_le hw X A B H G)
    (obs_le hw X A H) (obs_le hw X B J) (obs_le hw X B G)
    (hh F G) (hh H J) (hh F J) (hh H G)

end Dyson.Core.PortsMix
