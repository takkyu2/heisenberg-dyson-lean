module
public import Dyson.Core.Smooth.Limit

@[expose] public section
noncomputable section
namespace Dyson.Core.Enclosure
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Extension (site place row radius bill Band)
open Islands (wall)
open Watch (mask)
open Bridge (carry Program)
open Refresh (logbook)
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
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {i o : M.Grid} {D : Finset M.Grid}
variable {b₀ : ℝ}

def K (a : Root M) := carry M.p a.B (logbook a.x)
def Green (a : Root M) := Pin.res a.B M.z (K a)
def diag (a : Root M) := Green a a.i a.i

theorem flow (a : Root M) : Pass.Flow a.B a.B (K a) := by
  have ht := Bridge.carry_flow M.hp a.B (logbook a.x)
  have he : Bridge.stopAt a.B (logbook a.x) = a.B := by
    rw [← Refresh.forward_play];exact a.closed
  rw [he] at ht;exact ht

theorem diag_nn (a : Root M) : 0 ≤ diag a :=
  Bridge.res_positive (flow a).forward M.hz a.i a.i

theorem diag_le (M : Model) : M.pool diag ≤ 1 := by
  let F (l : Bridge.Strip M.L) (B : Finset M.Grid) :=
    ∑ i, Pin.res B M.z (carry M.p B l) i i
  have h := (Arch.tape_ok M.L M.hp M.n).1
  rw [pool_sum (G:=fun x => F (logbook x)) (fun _ _ _ => rfl),
    div_le_iff₀ M.Vpos,one_mul,← Refresh.assess_eq M.hL,← M.card]
  simp only [F,← h.reveal,Ports.assess_sum]
  exact (sum_le_sum (s:=univ) (fun i _ => Pin.assess_diag h.pure M.hz i)).trans_eq
    (by simp)

def stay (a : Root M) (D : Finset M.Grid) (i : M.Grid) :=
  ∑ j ∈ D, Green a i j

theorem stay_nn (a : Root M) (D : Finset M.Grid) (i : M.Grid) : 0 ≤ stay a D i :=
  sum_nonneg fun _ _ => Bridge.res_positive (flow a).forward M.hz _ _

theorem stay_le (a : Root M) (D : Finset M.Grid) (i : M.Grid) :
    stay a D i ≤ ∑ j ∈ D, site diag a j :=
  sum_le_sum fun _ _ => Bridge.res_dominant (flow a) M.hz _ _

theorem recur (a : Root M) (hi : i ∈ D) (hh : i ∉ a.B) :
    stay a D i = 1 + M.z * M.Fresh (fun y => stay a D (Refresh.jump a.x a.B y i)) := by
  have he := Bridge.res_identity (flow a) M.hz
  have hf (j) : Green a i j = (if i = j then 1 else 0) + M.z * (K a * Green a) i j := by
    have hj := congrArg (fun A : Network.M M.Grid => A i j) he
    simp only [Matrix.sub_mul,one_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Pin.blind_eq,Matrix.diagonal_apply,hh,ite_false] at hj
    exact sub_eq_iff_eq_add.mp hj
  have hv := Extension.carry_Fresh (place a i) (stay a D)
  rw [← show (K a *ᵥ stay a D) i = M.Fresh (fun y => stay a D (Refresh.jump a.x a.B y i))
    from hv]
  unfold stay
  conv_lhs => arg 2;ext j;rw [hf]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi,← Finset.mul_sum]
  congr 2
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]

theorem leaks (a : Root M) (hne : D.Nonempty) (hd : ∀ i ∈ D, i ∉ a.B)
    (hC : (∑ j ∈ D, site diag a j) ≤ C)
    (he : 0 ≤ ε)
    (hl : ∀ i ∈ D, M.Fresh (fun y => Ledger.one (Refresh.jump a.x a.B y i ∉ D)) ≤ ε) :
    1 ≤ ((1-M.z)+ε)*C := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image D (stay a D) hne
  let x := stay a D i
  have hx : 0 ≤ x := stay_nn ..
  have hp : x - ε*x ≤ M.Fresh (fun y => stay a D (Refresh.jump a.x a.B y i)) := by
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (hl i hi) hx) _)
    rw [← Avg.mul,← M.Fresh.const x] -- restore only the outer constant
    rw [← Avg.sub]
    apply M.Fresh.mono;intro y
    rw [Avg.const,Ledger.one]
    split
    · rw [one_mul,sub_self];exact stay_nn ..
    next h =>
      rw [zero_mul,sub_zero];exact hmin _ (not_not.mp h)
  have hh : 1 + M.z*(x-ε*x) ≤ x :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp M.hz.1)).trans_eq
      (recur a hi (hd _ hi)).symm
  apply le_trans _ (mul_le_mul_of_nonneg_left ((stay_le a D i).trans hC)
    (add_nonneg (sub_nonneg.mpr M.hz.2.le) he))
  change 1 ≤ ((1-M.z)+ε)*x
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr M.hz.2.le) (mul_nonneg he hx)]

end Dyson.Core.Enclosure
