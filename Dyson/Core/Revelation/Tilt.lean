module
public import Dyson.Core.Revelation.Limit

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def Probe (f : M α → ℝ) := ∀ X Y : M α, Linked X Y → ∀ p : ℝ,
  f (blend p X Y) = (1-p)*f X + p*f Y
theorem Probe.left {f : M α → ℝ} (h : Probe f) (A : M α) : Probe (fun X => f (A*X)) := by
  intro X Y hl p
  simpa only [blend,Matrix.mul_add,Matrix.mul_smul] using h _ _ (hl.left A) p

theorem Probe.right {f : M α → ℝ} (h : Probe f) (A : M α) : Probe (fun X => f (X*A)) := by
  intro X Y hl p
  simpa only [blend,Matrix.add_mul,Matrix.smul_mul] using h _ _ (hl.right A) p

def detAt (B : Finset α) (z : ℝ) (X : M α) := (1-z • (blind B * X)).det

theorem det_probe (B : Finset α) (z c : ℝ) : Probe (fun X => c*detAt B z X) := by
  intro X Y hl p
  have he := det_gate hl p 1 ((-z) • blind B) 1
  simp only [Matrix.smul_mul,mul_one] at he
  simp only [neg_smul,← sub_eq_add_neg] at he
  simp only [detAt,he]; ring

variable {t : Trial α Ω} {u : Trial α Ψ}

structure Tilt (a : Experiment t) where
  fresh : Finset α → Ω → ℝ → M α
  zero : ∀ B r, fresh B r 0 = (t.fresh B r).kernel
  smooth : ∀ B r i j, ContDiff ℝ 2 (fun y => fresh B r y i j)
  exact : ∀ (y : ℝ) (B : Finset α) (f : Ω → M α → ℝ), (∀ r, Probe (f r)) →
    ∑ r, t.wt r * f (t.view B r) (Network.wire y (a.path r)) =
      ∑ r, t.wt r * f (t.view B r) (fresh B (t.view B r) y)

namespace Tilt
variable {a : Experiment t} {b : Experiment u} (A : Tilt a) (D : Tilt b)

def both (B : Finset α) (r : Ω × Ψ) (y : ℝ) :=
  A.fresh B r.1 y * D.fresh (t.next B r.1) r.2 y

def join : Tilt (a.join b) where
  fresh := both A D
  zero B r := by rw [both,A.zero,D.zero]; rfl
  smooth B r i j := by
    simp only [both,Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (A.smooth _ _ _ _).mul (D.smooth _ _ _ _)
  exact y B f hf := by
    have h₁ (r : Ω) := D.exact y (t.next B r)
      (fun j X => f (t.view B r,j) (Network.wire y (a.path r)*X))
      (fun j => (hf _).left _)
    have h₂ (j : Ψ) := A.exact y B
      (fun r X => f (r,u.view (t.next B r) j)
        (X * D.fresh (t.next B r) (u.view (t.next B r) j) y))
      (fun r => (hf _).right _)
    simp only [Trial.next_seen] at h₂
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Trial.seq,Trial.joint,Trial.reveal,Experiment.join,Experiment.joinPath,
      both,wire_follow,Trial.next_seen,mul_assoc,← Finset.mul_sum,h₁]
    simp only [Finset.mul_sum,mul_left_comm (t.wt _) (u.wt _)]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp only [← Finset.mul_sum,h₂]

end Tilt

open Sweeps Dilute
namespace Tilt

def wait (α : Type) [Fintype α] [DecidableEq α] : Tilt (Arc.start α) where
  fresh _ _ _ := 1
  zero B _ := by
    change (1 : M α) = arrow (move (idle α).perm)
    rw [arrow_move,route_idle]
  smooth _ _ _ _ := contDiff_const
  exact y B f _ := by
    change (∑ _ : Unit, (1:ℝ)*f () (Network.wire y (idle α))) = _
    rw [wire_idle]; rfl

def burst (e : Edge L) (p : ℝ) (B : Finset (Site L)) (r : Bool) (y : ℝ) :=
  if Disjoint B {e.1,tip e} then blend p 1 (Network.wire y (bond e))
  else Network.wire y (fire e r)

theorem smooth_wire (a : Lift α) (i j : α) :
    ContDiff ℝ 2 (fun y => Network.wire y a i j) := by
  by_cases h : a.perm i = j <;> simp [Network.wire,h] <;> fun_prop

def gate (hL : 3 ≤ L) (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) : Tilt (coinGate hL e hp) where
  fresh := burst e p
  zero B r := by
    rw [burst,pick_eq,pick]
    split
    · rw [wire_zero]; rfl
    · cases r <;> simp [fire]; rfl
  smooth B r i j := by
    by_cases hd : Disjoint B {e.1,tip e} <;> simp only [burst,hd,↓reduceIte]
    · simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact contDiff_const.add (contDiff_const.mul (smooth_wire _ _ _))
    exact smooth_wire _ _ _
  exact y B f hf := by
    by_cases hd : Disjoint B {e.1,tip e}
    · simp [Trial.swap,Trial.bit,coinGate,hide,hd,burst,chance,fire,
        hf false _ _ (bond_linked hL y e) p]
      ring
    simp [Trial.swap,Trial.bit,coinGate,hide,hd,burst]

def run (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (l : List (Edge L)) → Tilt (tour hL hp l)
  | [] => wait _
  | e::l => (gate hL e hp).join (run hL hp l)

def grid (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (n : ℕ) → Tilt (schedule hL hp n)
  | 0 => wait _
  | n+1 => (grid hL hp n).join (run hL hp (sweep L))

end Tilt

variable {a : Experiment t} (A : Tilt a)
def factorAt (z : ℝ) (B : Finset α) (r : Ω) (y : ℝ) := detAt B z (A.fresh B r y)

theorem factor_zero (hz : z ∈ Set.Ico (0:ℝ) 1) (B : Finset α) (r : Ω) :
    factorAt A z B r 0 ≠ 0 := by
  rw [factorAt,A.zero,detAt,← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul]
  exact (op_det hz (t.fresh B r).submarkov B).ne_zero

theorem smooth_factor (z : ℝ) (B : Finset α) (r : Ω) : ContDiff ℝ 2 (factorAt A z B r) := by
  unfold factorAt
  simp only [detAt,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  generalize (univ : Finset α) = S
  induction S using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    apply ContDiff.mul _ ih
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    exact contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun k _ =>
      contDiff_const.mul (A.smooth _ _ _ _)))

end Dyson.Core.Revelation
