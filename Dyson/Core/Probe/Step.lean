module
public import Dyson.Core.Probe.Algebra

@[expose] public section
noncomputable section
namespace Dyson.Core.Probe
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}

def back (a : Root M) (y : M.Tape) : Root M :=
  {a with i := (Refresh.jump a.x a.B y).symm a.i}

@[simp] theorem back_arrive (a : Root M) (y : M.Tape) : back (a.arrive y) y = a := by
  simp [back,Root.arrive]

@[simp] theorem arrive_back (a : Root M) (y : M.Tape) : (back a y).arrive y = a := by
  simp [back,Root.arrive]

theorem flow_rev (G : Step M → ℝ) :
    M.flow (fun e => G (back e.1 e.2,e.2)) = M.flow G := by
  rw [flow_swap,flow_swap G]
  apply congrArg M.Fresh.op;funext y
  rw [← pool_jump _ y];simp

def ahead (M : Model) (a : Root M) (y : M.Tape) := a.D y
def behind (M : Model) (a : Root M) (y : M.Tape) := (back a y).D y

theorem behind_eq (a : Root M) (y : M.Tape) (v : Point) :
    behind M a y = v ↔ (a.shift (-v)).D y = v := by
  constructor
  · rintro rfl
    have he := (back a y).arrive_eq y
    rw [arrive_back] at he
    have ht : a.shift (-behind M a y) = back a y := by
      conv => lhs;arg 1;rw [he]
      rw [Root.shift_shift,behind,add_neg_cancel,Root.shift_zero]
    rw [ht];rfl
  intro h
  have he := (a.shift (-v)).arrive_eq y
  rw [h,Root.shift_shift,neg_add_cancel,Root.shift_zero] at he
  have ht := congrArg (fun b => back b y) he
  simp only [back_arrive] at ht
  rw [behind,← ht,h]

theorem back_eq (a : Root M) (y : M.Tape) : back a y = a.shift (-behind M a y) := by
  have he := (back a y).arrive_eq y
  rw [arrive_back] at he
  conv => rhs;arg 1;rw [he]
  rw [Root.shift_shift,behind,add_neg_cancel,Root.shift_zero]

abbrev Rand := (M : Model) → Root M → M.Tape → Point

def prob (D : Rand) (v : Point) : Pointed.Field :=
  fun M a => M.Fresh fun y => Ledger.one (D M a y = v)

theorem prob_nn (D : Rand) (v : Point) (a : Root M) : 0 ≤ prob D v M a :=
  M.Fresh.ge fun _ => Ledger.one_nn _

theorem prob_le (D : Rand) (v : Point) (a : Root M) : |prob D v M a| ≤ 1 := by
  rw [abs_of_nonneg (prob_nn ..)]
  exact M.Fresh.le fun _ => by unfold Ledger.one;split <;> norm_num

def samples (D : Rand) (F : Point → Pointed.Field) : Pointed.Field :=
  fun M a => M.Fresh fun y => F (D M a y) M a

def Regular (s : ℝ) (φ : Filter Model) (D : Rand) :=
  (∀ v, Observable φ (prob D v)) ∧
  (∀ᶠ M in φ, ∀ R : ℕ, M.flow (fun e => Ledger.one (D M e.1 e.2 ∉ cube 0 R))
    ≤ Journey.major s 0 * (Journey.ratio^R)^8)

theorem forward (H : Fine s φ) : Regular s φ ahead := by
  constructor
  · intro v
    exact H.observable (f:=fun d _ => Ledger.one (d=v)) (fun d => constant _)
      (C:=1) zero_le_one fun d _ => by unfold Ledger.one;split <;> norm_num
  filter_upwards [H.time] with M ht R
  rw [← ht]
  apply le_trans _ (Journey.far_bound M 0 R)
  apply M.flow.mono
  intro e
  rw [Ledger.one,pow_zero]
  split
  next h =>
    have hv : ¬ near 0 (hop e) R := mt mem_cube.mpr h
    have hr : R ≤ Journey.steps e := by
      by_contra! hh
      exact hv ((Journey.short e).mono hh.le)
    rw [ite_eq_left hr]
  split <;> norm_num

theorem backward (H : Fine s φ) : Regular s φ behind := by
  constructor
  · intro v
    have he : prob behind v = trans (-v) (prob ahead v) := by
      funext M a;unfold trans prob;apply congrArg M.Fresh.op;funext y
      apply congrArg Ledger.one;exact propext (behind_eq ..)
    rw [he]
    exact displaced ((forward H).1 v) _
  filter_upwards [(forward H).2] with M ht R
  have he := ht R
  rw [← flow_rev] at he
  exact he

theorem Regular.observe {D : Rand} (H : Regular s φ D)
    {f : Point → Pointed.Field} (hf : ∀ v, Observable φ (f v)) (hC : 0 < C)
    (hb : ∀ v M a, |f v M a| ≤ C) : Observable φ (samples D f) := by
  apply Observable.close
  intro ε he
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one Journey.ratio_range.1.le
    Journey.ratio_range.2).pow 8).const_mul (Journey.major s 0) |>.const_mul C
  norm_num at ht
  obtain ⟨R,hR⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let E := cube 0 R
  refine ⟨_, sum_obs E (fun v M a => prob D v M a * f v M a)
    (fun v _ => mult (H.1 v) (hf v) one_pos (fun _ a => prob_le D v a)),?_⟩
  filter_upwards [H.2] with M hM
  refine lt_of_le_of_lt (le_trans ?_ (mul_le_mul_of_nonneg_left (hM R) hC.le)) hR
  rw [dev,flow_eq,← Avg.scale]
  refine M.pool.mono fun a => ?_
  simp only [prob,← Avg.mul,← Avg.sum,samples,← Avg.sub,← Avg.scale]
  refine (M.Fresh.abs_le _).trans (M.Fresh.mono fun y => ?_)
  simp only [Ledger.one,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq]
  by_cases hv : D M a y ∈ E
  · simp [show D M a y ∈ cube 0 R from hv,hv]
  simp [show D M a y ∉ cube 0 R from hv,hv,hb _ M a]

end Dyson.Core.Probe
