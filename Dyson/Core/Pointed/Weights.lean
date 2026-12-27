module
public import Dyson.Core.Pointed.Pool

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

theorem flow_fiber (G : M.Grid → M.Tape → M.Tape → ℝ) :
    M.flow (fun e => G e.1.i e.1.x e.2) = (∑ i, duo M.p M.h (G i)) / M.V := by
  simp only [duo_eq,← weigh_sum,flow_eq]
  exact pool_sum fun _ _ _ => rfl

theorem flow_bound {G : M.Grid → M.Tape → M.Tape → ℝ}
    (hg : ∀ i, duo M.p M.h (G i) ≤ C) :
    M.flow (fun e => G e.1.i e.1.x e.2) ≤ C := by
  rw [flow_fiber,(div_le_iff₀' M.Vpos)]
  have he := sum_le_sum (s:=univ) fun i _ => hg i
  rw [sum_const,card_univ,nsmul_eq_mul,M.card] at he
  exact he

def dx (e : Step M) := e.1.dx e.2
def hop (e : Step M) := e.1.D e.2
def fromPt (e : Step M) := e.1
def toPt (e : Step M) := e.1.arrive e.2
def grad (U : Root M → ℝ) (e : Step M) := U (toPt e) - U (fromPt e)

theorem step_eq (e : Step M) : toPt e = (fromPt e).shift (hop e) := Root.arrive_eq _ _

theorem one_step (M : Model) : M.flow (fun e => dx e ^ 2) = kinetic M.n M.L M.p M.h :=
  pool_sum (G:=fun x B => energy M.p (Refresh.delta x B)) fun _ _ _ => rfl

def rate (s : ℝ) := 4096*exp (120*s)
theorem rate_pos (s : ℝ) : 0 < rate s := by unfold rate;positivity

theorem dx_second (M : Model) : M.flow (fun e => dx e ^ 2) ≤ rate M.temp := by
  rw [one_step,rate,Model.temp,← mul_assoc]
  exact kinetic_bound M.hL M.hp M.field.le M.small M.n

theorem right_bound (M : Model) :
    M.flow (fun e => Reach.right e.1.i e.1.x e.2) ≤ exp (120*M.temp) := by
  rw [Model.temp,← mul_assoc]
  exact flow_bound (G:=Reach.right) (fun i => Reach.right_bound M.hL M.hp M.field.le M.small M.n i)

theorem dx_fourth (M : Model) : M.flow (fun e => dx e ^ 4) ≤ rate M.temp := by
  apply le_trans (b:= M.flow (fun e => 4096 * Reach.right e.1.i e.1.x e.2))
  · exact M.flow.mono fun _ => Reach.fourth M.hL _ _ _ _
  rw [Avg.scale]
  exact mul_le_mul_of_nonneg_left (right_bound M) (by norm_num)

theorem hop_fourth (M : Model) (d : Fin 3) :
    M.flow (fun e => (hop e d : ℝ) ^ 4) ≤ rate M.temp := by
  apply le_trans (b:= M.flow (fun e => 4096 * Reach.right e.1.i e.1.x e.2))
  · exact M.flow.mono fun _ => Reach.D_fourth M.hL _ _ _ _ d
  rw [Avg.scale]
  exact mul_le_mul_of_nonneg_left (right_bound M) (by norm_num)

theorem exceptional [NeZero k] (M : Model) (hk : k ∣ M.n) (r : ℕ) :
    M.flow (fun e => bad r k e.1.i e.1.x e.2) ≤
      error M.temp k (Fintype.card (Window (radius r))) + loss M.temp r :=
  flow_bound (G:=bad r k) fun i => bad_bound M.hL M.hp M.field.le M.small hk r i

def P (U : Root M → ℝ) (a : Root M) := M.Fresh fun y => U (a.arrive y)
def mean (a : Root M) := M.Fresh a.dx

theorem stationary (U : Root M → ℝ) : M.pool (P U) = M.pool U := flow_end _
theorem decreases (U : Root M → ℝ) :
    M.pool (fun a => P U a ^ 2) ≤ M.pool (fun a => U a ^ 2) := by
  apply le_trans _ (stationary _).le
  exact M.pool.mono fun a => M.Fresh.square fun y => U (a.arrive y)

end Dyson.Core.Pointed
