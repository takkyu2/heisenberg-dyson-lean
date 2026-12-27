module
public import Dyson.Core.Pointed.Query

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}

def expect (f : Point → Pattern → ℝ) (a : Root M) :=
  M.Fresh fun y => f (a.D y) (stamp a)

def mismatch (k R : ℕ) [NeZero k] (s : ℝ) (M : Model) :=
  ∑ V : Signals k (Window R), |Bins.mass M.p M.n V - Bins.chance s V|

theorem predict_bound (hC : 0 ≤ C) (hf : ∀ d u, |f d u| ≤ C)
    (hk : k ∣ M.q) (hL : 2*(Bins.radius r+1)<M.L) (s : ℝ) (a : Root M) :
    |expect f a - predict k (Bins.radius r) s f (stamp a)| ≤
      2*C * M.Fresh (fun y => bad r k a.i a.x y) + C*mismatch k (Bins.radius r) s M := by
  let R := Bins.radius r
  let g (V : Signals k (Window R)) := f (pointMap R (stamp a) V) (stamp a)
  let w := edge R a.i
  let t := M.Fresh (fun y => g (heard k w y))
  apply (abs_sub_le _ t _).trans
  refine add_le_add ?_ ?_
  · apply (M.Fresh.difference _ _).trans
    rw [← Avg.scale]
    refine M.Fresh.mono fun y => ?_
    by_cases hb : bad r k a.i a.x y = 1
    · rw [hb,mul_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hf _ _) (hf _ _))
    have he : g (heard k w y) = f (a.D y) (stamp a) := by unfold g;rw [good_step a y hk hL hb]
    rw [he,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Ledger.one_nn _)
  have he : t = ∑ V, Bins.mass M.p M.n V * g V := dice_scope _ _ (inject hL a.i) g
  rw [he]
  change |(∑ V, Bins.mass M.p M.n V * g V) - (∑ V, Bins.chance s V * g V)| ≤ _
  rw [← sum_sub_distrib,mismatch,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun V _ => ?_
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf _ _) (abs_nonneg _)

structure Fine (s : ℝ) (φ : Filter Model) : Prop where
  large : Tendsto Model.j φ atTop
  time : ∀ᶠ M in φ, M.temp = s

theorem Fine.side (H : Fine s φ) : Tendsto Model.L φ atTop :=
  tendsto_atTop.mpr fun b => (H.large.eventually (eventually_ge_atTop b)).mono fun M hm =>
    show b ≤ 2*(M.j+2) by change b ≤ M.j at hm;omega

theorem Fine.bin (H : Fine s φ) (k : ℕ) [NeZero k] : ∀ᶠ M in φ, k ∣ M.q :=
  H.large.eventually (res_mul k (NeZero.ne _))

theorem Fine.grain (H : Fine s φ) : Tendsto Model.n φ atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [H.bin (b+1)] with M hM
  exact (Nat.le_succ b).trans (Nat.le_of_dvd (NeZero.pos _) (hM.trans M.fine))

theorem Fine.mismatch (H : Fine s φ) (k R : ℕ) [NeZero k] :
    Tendsto (Pointed.mismatch k R s) φ (𝓝 0) := by
  have ht (V : Signals k (Window R)) :
      Tendsto (fun M : Model => |Bins.mass M.p M.n V - Bins.chance s V|) φ (𝓝 0) := by
    have hu := chance_arbitrary s V H.grain ((H.bin k).mono fun M h => h.trans M.fine)
    have hh := (hu.sub_const (Bins.chance s V)).abs
    rw [sub_self,abs_zero] at hh
    apply hh.congr'
    filter_upwards [H.time] with M hM
    rw [← show M.p*(M.n:ℝ) = s from hM,mul_div_cancel_right₀ _ (by exact_mod_cast M.nonempty : (M.n:ℝ) ≠ 0)]
  unfold Pointed.mismatch
  simpa using! tendsto_finsetSum univ (fun V _ => ht V)

end Dyson.Core.Pointed
