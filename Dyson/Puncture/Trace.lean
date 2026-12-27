module
public import Dyson.Puncture.Field
public import Dyson.Core.Disk.Clock
public import Dyson.Core.FreeEnergy.Trial

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator
open Dyson.Core.Quantum Dyson.Core.FreeEnergy NormedSpace
variable {h : ℝ} {x y : Site L}

def skip (D : Finset (Site L)) (e : Edge L) : Lift (Site L) :=
  plain (Equiv.swap e.1 (finish D e))

def action (D : Finset (Site L)) (s h : ℝ) :=
  exponentOp Prod.fst (finish D) s h

theorem action_self (D : Finset (Site L)) (s h : ℝ) :
    (action D s h).IsHermitian := exponentOp_hermitian _ _ _ _

theorem skip_pair (D : Finset (Site L)) (e : Edge L) :
    transport 0 (skip D e) = pair e.1 (finish D e) := by
  ext σ τ
  simp only [pair, Matrix.of_apply, transport_apply, zero_mul, Complex.exp_zero]
  rfl

theorem distribution (D : Finset (Site L)) (hs : 0 ≤ s) (f : Equiv.Perm (Site L) → ℝ) :
    HasSum (fun ω : History (Edge L) => prior s ω * f (run (skip D) ω).perm)
      (∑ τ, lawPerm D s τ * f τ) := by
  simpa only [mul_one] using!
    clock_distribution (b := skip D) (x := Prod.fst) (y := finish D) (fun _ => rfl) hs 1 f

theorem complex_perms (D : Finset (Site L)) (hs : 0 ≤ s) (f : Equiv.Perm (Site L) → ℂ) :
    HasSum (fun ω : History (Edge L) => (prior s ω:ℂ) * f (run (skip D) ω).perm)
      (∑ π, (lawPerm D s π:ℂ) * f π) := by
  have hr := Complex.hasSum_ofReal.mpr (distribution D hs (fun π => (f π).re))
  have hi := Complex.hasSum_ofReal.mpr (distribution D hs (fun π => (f π).im))
  have he := hr.add (hi.mul_right Complex.I)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,← Finset.sum_add_distrib,
    mul_assoc,← mul_add,Complex.re_add_im] at he
  exact he

theorem matrix_perms (D : Finset (Site L)) (hs : 0 ≤ s) (B : Op (Site L)) :
    Disk.functional (lawPerm D s) B = (vacuum (Edge L) s:ℂ) *
      trace (B * NormedSpace.exp (action D s 0)) := by
  have h := complex_perms D hs (fun π : Equiv.Perm (Site L) => trace (B * transport 0 (plain π)))
  have h' := h.sigma (fun n => hasSum_fintype (fun w : Fin n → Edge L =>
    (prior s ⟨n,w⟩:ℂ) * trace (B * transport 0 (plain (run (skip D) ⟨n,w⟩).perm))))
  apply h'.unique
  have he := gibbs_clock (skip D) 1 s B 0
  have hu : action D s 0 = (-(1:ℂ)) • hamiltonian (skip D) s 0 := by
    simp [action,exponentOp,hamiltonian,exchange,skip_pair]
  rw [one_mul,partition,Complex.ofReal_one,← hu] at he
  convert he using 1
  funext n
  simp only [Finset.mul_sum,prior,run,← seamTrace_eq]
  refine sum_congr (by ext; simp) fun w _ => ?_
  have hp (a : Lift (Site L)) : transport 0 (plain a.perm) = transport 0 a := by
    ext σ τ
    simp only [transport_apply,zero_mul]; rfl
  rw [hp]

theorem exp_action (D : Finset (Site L)) (s h : ℝ) :
    exp (action D s h) = field (Site L) h * exp (action D s 0) := by
  have hc : Commute (Mz (Site L)) (∑ e : Edge L, pair e.1 (finish D e)) := by
    change _ * _ = _ * _
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun e _ => by rw [← skip_pair]; exact (Mz_commute _ _).eq
  simp only [action,exponentOp,Complex.ofReal_zero,zero_smul,zero_add,field_exp]
  exact Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)

end Dyson.Puncture
