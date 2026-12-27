module
public import Dyson.Tracks.Limit

@[expose] public section
noncomputable section
namespace Dyson.Tracks
open Finset Filter Topology Dyson.Core Dyson.Core.Pointed Dyson.Gas Dyson.Screen Matrix
open Dyson.Core.Quantum Dyson.Core.FreeEnergy.Reflect
open Dyson.Puncture
open scoped Matrix.Norms.Operator
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {A U : Op (Site L)} {z : ℝ}

def fee := 4*Real.exp 1 + 1

theorem fee_pos : 0 < fee := by unfold fee;positivity

def Safe (μ : Mesh L) (N : ℕ) (h : ℝ) :=
  ∀ B : Finset (Site L), B.card ≤ 2 →
    value h (wait B μ.d ^ N) ≤ fee * Screen.total μ N h

theorem safe (hs : 0 ≤ s) (hf : ∀ B : Finset (Site L), B.card ≤ 2 →
    Z B s h ∅ ≤ 4*Real.exp 1 * HalfPlane.pinZ L s h ∅) :
    ∀ᶠ g : Grid L s in fine L s, Safe g.p (g.n+g.n) h := by
  unfold Safe
  rw [eventually_all]
  intro B
  by_cases hb : B.card ≤ 2
  · have ht := (Grid.total_limit L s h).const_mul fee
    have he : Z B s h ∅ < fee * HalfPlane.pinZ L s h ∅ := by
      unfold fee; linarith [hf B hb,Layer.pin_pos (L:=L) hs h]
    filter_upwards [(convergence B hs h).eventually_lt ht he] with g hg _
    exact hg.le
  · exact Eventually.of_forall fun _ hh => (hb hh).elim

theorem length_record (B : Finset (Site L)) (r : Story L) :
    (record B r).length = r.length := by
  induction r generalizing B <;> simp [record, *]

theorem Safe.stack_le (hu : Safe μ (4*n) h) (hn : 0 < n) (hb : B.card ≤ 2)
    (hr : r.length = 4*n) :
    value h (stack μ B (record B r)).prod ≤ fee*Screen.total μ (4*n) h +
      (value h (1:Op (Site L))/(↑(4*n:ℕ):ℝ))*Screen.hits r := by
  have hp := zero_le_one.trans (total_ge μ (4*n) h)
  have hC := mul_nonneg fee_pos.le hp
  have he := weighted _ (stack_clean μ B (record B r)) hn
    (by rw [stack_len,length_record,hr]) h
  have hc := he.trans (cost_le μ hb _ h (by omega) hC hu)
  rw [length_record,hr] at hc
  have ht : 0 < (↑(4*n:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc (↑(4*n:ℕ):ℝ) (_/_),mul_div_cancel₀ _ ht.ne']
  exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hits_record _ _) (value_empty _ _)))

theorem mean_hits (μ : Mesh L) (n : ℕ) :
    μ.run n Screen.hits = n*(μ.d*Fintype.card (Edge L)) := by
  induction n with
  | zero => simp [Screen.hits]
  | succ n ih =>
    rw [Mesh.front]
    simp only [Screen.hits,Avg.add,Avg.const,ih,Mesh.expand,bill,sum_const,
      card_univ,nsmul_eq_mul,Nat.cast_succ]
    ring

end Dyson.Tracks
