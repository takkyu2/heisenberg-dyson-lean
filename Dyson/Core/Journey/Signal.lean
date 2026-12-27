module
public import Dyson.Core.Journey.Moment

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}
open Extension (fourth fourth_nn)
variable {D G : Step M → ℝ} {F U : Root M → ℝ}

def weight (t : Fin 3) (w : Point) : Pointed.Field :=
  fun M a => M.Fresh (fun y => signal t w (a,y))

theorem signal_square (M : Model) (t : Fin 3) (w : Point) :
    M.flow (fun e => signal t w e ^ 2) ≤ major M.temp 2 := by
  apply le_trans _ (moments M 2)
  exact M.flow.mono fun e => by
    rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (signal_bound ..) 2

theorem visible (H : Pointed.Fine s φ) (t : Fin 3) (w : Point) :
    Observable φ (weight t w) := by
  apply Observable.close
  intro ε he
  obtain ⟨C,hC⟩ := exists_gt (max (major s 2/ε) 0)
  have hp := lt_of_le_of_lt (le_max_right _ _) hC
  let f (x : ℝ) (u : Pattern) := cap C ((if u.2 0 then 1 else 0)*x)
  have hf (x) : Cyl (f x) := (mobile 0).comp fun b => cap C ((if b then 1 else 0)*x)
  refine ⟨_,local_line t (unit w) H hf hp.le (fun _ _ => cap_bound hp _),?_⟩
  filter_upwards [H.time] with M hM
  have hd : M.flow (fun e => signal t w e ^2) / C < ε := by
    apply (div_le_div_of_nonneg_right (signal_square M t w) hp.le).trans_lt
    rw [hM,div_lt_iff₀' hp]
    exact (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hC)
  apply lt_of_le_of_lt _ hd
  rw [flow_eq,← Avg.div]
  apply M.pool.mono
  intro a
  apply (M.Fresh.difference _ _).trans
  rw [← Avg.div]
  apply M.Fresh.mono
  intro y
  have hh : f (line t (unit w) 0 (strip (a,y)) a.i) (stamp a) =
      cap C (signal t w (a,y)) := by
    by_cases h : a.i ∈ a.B <;> simp [f,Pointed.stamp,h,signal,Islands.free]
  rw [hh]
  exact cap_tail hp _

theorem fourth_ineq (μ : Avg α) (f : α → ℝ) : μ f ^4 ≤ μ (fun a => f a^4) := by
  have he := pow_le_pow_left₀ (sq_nonneg _) (μ.square f) 2
  simpa only [← pow_mul,Nat.reduceMul] using he.trans (μ.square (fun a => f a^2))

theorem fourth_weight (M : Model) (t : Fin 3) (w : Point) (q : ℕ) (hq : q = 4 ∨ q = 8) :
    M.pool (fun a => weight t w M a ^q) ≤ major M.temp q := by
  apply le_trans _ (moments M q)
  rw [flow_eq]
  apply M.pool.mono
  intro a
  have hh : M.Fresh (fun y => signal t w (a,y) ^ q) ≤
      M.Fresh (fun y => (steps (a,y):ℝ)^q) := by
    apply M.Fresh.mono
    intro y
    have he : Even q := by rcases hq with rfl|rfl <;> decide
    rw [← he.pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (signal_bound ..) _
  apply le_trans _ hh
  rcases hq with rfl|rfl
  · exact fourth_ineq M.Fresh _
  have hv := pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even 4) _)
    (fourth_ineq M.Fresh (fun y => signal t w (a,y))) 2
  simpa only [← pow_mul,Nat.reduceMul] using! hv.trans (M.Fresh.square
    (fun y => signal t w (a,y)^4))

end Dyson.Core.Journey
