module
public import Dyson.Screen.Uniform
public import Dyson.Screen.Tests

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

def base (z : ℝ) (B : Finset (Site L)) (r : Story L) := Pin.coeff z (Exposure.move (dest r)) B

def objective (z : ℝ) (_ : Mesh L) (B : Finset (Site L)) (r : Story L) (X : Aug (Site L)) :=
  base z B r * score z X

def prize (z : ℝ) (p : Mesh L) (B : Finset (Site L)) (r : Story L) (X : Aug (Site L)) :=
  base z B r * gain z (sheet p B r) * (disc z X).det

theorem base_bound (z : ℝ) : Modest Stage.time (fun a : Stage L => base z a.S a.path) :=
  Modest.finite (fun b : Finset (Site L) × Equiv.Perm (Site L) => Pin.coeff z (Exposure.move b.2) b.1)
    (fun a : Stage L => (a.S,dest a.path))

theorem objective_ok (z : ℝ) : Admissible (L:=L) (objective z) := by
  refine ⟨fun _ _ _ => score_test _ _,?_⟩
  have hh : Test (fun X : Aug (Site L) => score z X) := by simpa using score_test (α:=Site L) z 1
  exact (base_bound (L:=L) z).mul (Modest.test hh _ (Stage.frame_bound (L:=L) id fun a => le_abs_self a.time))

theorem prize_ok (hz : z ∈ Set.Ico (0:ℝ) 1) : Admissible (L:=L) (prize z) := by
  refine ⟨fun _ _ _ => test_disc _ _,?_⟩
  have hh : Test (fun X : Aug (Site L) => (disc z X).det) := by simpa using test_disc (L:=L) z 1
  exact ((base_bound (L:=L) z).mul (Stage.gainAt hz)).mul
    (Modest.test hh _ (Stage.frame_bound (L:=L) id fun a => le_abs_self a.time))

def ticket (z : ℝ) (B : Finset (Site L)) (r : Story L) := Pin.part z (Exposure.move (dest r)) B
def bank (μ : Mesh L) (z : ℝ) (r : Story L) := ∑ B, ticket z B r * gain z (sheet μ B r)

theorem disintegrate (hz : z ∈ Set.Ico (0:ℝ) 1) (μ : Mesh L) (n : ℕ) (B : Finset (Site L)) :
    μ.run n (fun r => ticket z B r * gain z (sheet μ B r)) -
    μ.run n (fun r => ticket z B r * gain z (raw (roll r) B)) =
      Correction (prize z) μ B n - Correction (objective z) μ B n := by
  have h (r : Story L) : prize z μ B (record B r) (sheet μ B r) =
      objective z μ B (record B r) (sheet μ B r) := by
    rw [prize,sheet_record,objective,score_eq hz (sheet_sub ..)]
    ring
  have h₁ (r : Story L) : prize z μ B (record B r) (raw (roll r) B) =
      ticket z B r * gain z (sheet μ B r) := by
    rw [prize,sheet_record,base,recorded_coeff,mul_right_comm,raw_part];rfl
  have h₂ (r : Story L) : objective z μ B (record B r) (raw (roll r) B) =
      ticket z B r * gain z (raw (roll r) B) := by
    rw [objective,base,recorded_coeff,score_eq hz (raw_sub ..),← mul_assoc,raw_part];rfl
  simp only [Correction,h,h₁,h₂];ring

theorem bank_bound (hz : z ∈ Set.Ico (0:ℝ) 1) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Mesh L) (n : ℕ), n*p.d = s →
    |p.run n (bank p z) - p.run n (fun r => 4 * Pin.X2 (dest r) z (Arc.d (roll r)))| ≤ C*p.d := by
  obtain ⟨a,ha,hu⟩ := (prize_ok (L:=L) hz).vanish s
  obtain ⟨b,hb,hv⟩ := (objective_ok (L:=L) z).vanish s
  refine ⟨Fintype.card (Finset (Site L))*(a+b),by positivity,fun p n hs => ?_⟩
  have he (r : Story L) : 4 * Pin.X2 (dest r) z (Arc.d (roll r)) =
      ∑ B,ticket z B r * gain z (raw (roll r) B) := (part_gain (roll r) hz).symm
  unfold bank
  simp only [he,Avg.sum,← sum_sub_distrib,disintegrate hz]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun B _ => (abs_sub ..).trans (by rw [add_mul];exact add_le_add (hu p B n hs) (hv p B n hs))

end Dyson.Screen
