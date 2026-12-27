module
public import Dyson.Core.Pointed.Chain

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
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}

def cap (C x : ℝ) := max (-C) (min C x)

theorem cap_bound (hC : 0 < C) (x : ℝ) : |cap C x| ≤ C := by
  rw [abs_le,cap]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem cap_tail (hC : 0 < C) (x : ℝ) : |x-cap C x| ≤ x^2 / C := by
  rw [le_div_iff₀ hC,cap,max_def,min_def]
  split_ifs <;> rw [← abs_of_pos hC,← abs_mul,abs_le] <;> constructor <;>
    (try rw [abs_of_pos hC]) <;> nlinarith

theorem cost (g : ℝ → ℝ) (M : Model) (hC : 0 < C) :
    dev (motion g) (motion (cap C ∘ g)) M ≤ M.flow (fun e => g (dx e) ^ 2)/C := by
  rw [flow_eq,← Avg.div]
  apply M.pool.mono
  intro a
  apply (M.Fresh.difference _ _).trans
  rw [← Avg.div]
  exact M.Fresh.mono fun y => cap_tail hC _

theorem priced (H : Fine s φ) (g : ℝ → ℝ)
    (hg : ∀ M : Model, M.flow (fun e => g (dx e)^2) ≤ rate M.temp) :
    Observable φ (motion g) := by
  apply Observable.close
  intro ε he
  obtain ⟨C,hC⟩ := exists_gt (max (rate s/ε) 0)
  have hp := lt_of_le_of_lt (le_max_right _ _) hC
  refine ⟨_,moving H hp (fun x => cap_bound hp (g x)),?_⟩
  filter_upwards [H.time] with M hM
  apply (cost g M hp).trans_lt
  apply (div_le_div_of_nonneg_right (hg M) hp.le).trans_lt
  rw [hM,div_lt_iff₀' hp]
  exact (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hC)

theorem drift (H : Fine s φ) : Observable φ (fun _ => mean) :=
  priced H id dx_second

theorem quadratic (H : Fine s φ) : Observable φ (motion (fun x => x^2)) :=
  priced H _ (fun M => by simp only [← pow_mul];exact dx_fourth M)

theorem lag_second (M : Model) (j : ℕ) :
    M.pool (fun a => (P^[j] mean a)^2) ≤ rate M.temp := by
  induction j with
  | zero => exact (M.pool.mono (fun a => M.Fresh.square a.dx)).trans (dx_second M)
  | succ j ih => simp only [iterate_succ_apply'];exact (decreases _).trans ih

theorem cap_corr (hC : 0 < C) (x y : ℝ) :
    |x*y-cap C x*y| ≤ (x^4+y^2)/(2*C) := by
  rw [← sub_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right (cap_tail hC x) (abs_nonneg _)).trans
  field_simp
  nlinarith [sq_nonneg (x^2-|y|),sq_abs y]

def truncated (C : ℝ) (j : ℕ) : Field :=
  applyStep (cap C) fun _ => P^[j] mean

theorem cut_error (hC : 0 < C) (M : Model) (j : ℕ) :
    |corr M j - M.pool (truncated C j M)| ≤ rate M.temp / C := by
  change |M.flow (fun e => dx e * (P^[j] mean) (toPt e)) -
    M.flow (fun e => cap C (dx e) * (P^[j] mean) (toPt e))| ≤ _
  apply (M.flow.difference _ _).trans
  apply (M.flow.mono (fun e => cap_corr hC (dx e) (P^[j] mean (toPt e)))).trans
  rw [Avg.div,Avg.add,show M.flow (fun e => (P^[j] mean (toPt e))^2) =
      M.pool (fun a => (P^[j] mean a)^2) from flow_end (fun a : Root M => (P^[j] mean a)^2)]
  apply (div_le_div_of_nonneg_right (add_le_add (dx_fourth M) (lag_second M j))
    (by positivity)).trans
  exact le_of_eq (by ring)

end Dyson.Core.Pointed
