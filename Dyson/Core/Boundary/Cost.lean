module
public import Dyson.Core.Boundary.Weighted

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {D : Finset ι}

def price (s h K : ℝ) := s * (coefficient (12*s) K (s*K)/h)

theorem price_nn (hs : 0 ≤ s) (hh : 0 < h) (hk : 0 ≤ K) : 0 ≤ price s h K := by
  unfold price coefficient Switches.bill
  have := factor_pos (s*K)
  positivity

theorem bill_le [NeZero n] (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) (hk : 0 ≤ K) :
    influence (s/n) (fugacity n h) K (s*K) ≤ coefficient (12*s) K (s*K) / h := by
  have ha : 0 ≤ s/n := by positivity
  have hb : 0 ≤ Switches.bill := by unfold Switches.bill;positivity
  have hz := (field_range (n:=n) hh).2
  apply le_trans _ (fee_bound ha hz hk (mul_nonneg hs hk) (by positivity) hh (mesh_cost hs hh))
  exact le_mul_of_one_le_left (gain_nn ha hz hk _) (by
    exact le_add_of_nonneg_right (by positivity))

theorem mesh_bound [NeZero k] [NeZero m] (H : Local F T K) (hL : 2 ∣ L)
    (D : Finset (Edge L)) (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hp : s/((k*m:ℕ):ℝ) ∈ Set.Icc (0:ℝ) (1/4)) :
    (∑ y, |discrete (shuffleDay hL ∘ hide D) (s/((k*m:ℕ):ℝ)) h
      (fun x : Sheet (Edge L) (k*m) => (F y ∘ purge D) (record x)) -
      meshMean (shuffleDay hL) s h (k*m) (fun x => F y (record x))|) ≤ D.card * price s h K := by
  have hb := Switches.compare (cubic (k*m) hL).panel hp (uniform hp.1 _) (field_range (n:=k*m) hh)
    (H.scope (m:=m) hs) (lower_limited (span (k*m) D) hp.1)
  simp_rw [cut_discrete hL D _ h (m:=m) (k:=k),← panel_mean,lower_cost _ hp.1,span_card] at hb
  apply hb.trans
  rw [Nat.cast_mul (k*m) D.card,mul_comm (((k*m:ℕ):ℝ)) _,mul_assoc (D.card:ℝ),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (k*m))),price,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bill_le hs hh H.bound) hs) (by positivity)

theorem cut_bound [NeZero k] (H : Local F T K) (hL : 2 ∣ L)
    (D : Finset (Edge L)) (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    ∑ y, |sever D s h (F y) - observe s h (F y)| ≤ D.card * price s h K := by
  have ht (y) := ((expectation_limit (masked (cubic_day hL) D) hs h
    (F y ∘ purge D)).sub (observe_limit (ρ:=shuffleDay hL) (cubic_day _) hs h (F y))).abs
  apply le_of_tendsto (tendsto_finsetSum univ (fun y _ => ht y))
  filter_upwards [fine (k:=k) hs] with m hm
  have : NeZero m := ⟨hm.1.ne'⟩
  exact mesh_bound H hL D hs hh hm.2

end Dyson.Core.Boundary
