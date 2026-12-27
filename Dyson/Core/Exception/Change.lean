module
public import Dyson.Core.Exception.Count

@[expose] public section
noncomputable section
namespace Dyson.Core.Exception
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Revelation Dilute
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {a : Lift α} {B D : Finset α} {i j : α} {z w p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]
open Dyson.Core.Pointed Refresh FieldLaw
variable {M : Model} {u j : ℕ} {hs : Bracket s u} {φ : Filter Model}

def normAt (M : Model) (h : ℝ) := Revelation.norm (many M.L M.hp M.n).trial (exp (-h))

def halfGain (M : Model) := sampleGain M.hL M.p (exp (-(M.h/2))) M.n

def shrink (M : Model) (u : ℕ) :=
  exp (-(M.h/2)*(4*smallRate u*M.V)) * normAt M (M.h/2) / normAt M M.h

def rare (M : Model) (u : ℕ) (B : Finset M.Grid) := high (2*(4*smallRate u*M.V)) B

theorem outside (M : Model) (u : ℕ) (B : Finset M.Grid) :
    rare M u B = if Arch.thin M.L u B then 0 else 1 := by
  rw [rare,high,Arch.thin,Nat.le_floor_iff (by have := smallRate_pos u; positivity),M.card]
  split_ifs <;> linarith

theorem normAt_pos (M : Model) (hh : 0 < h) : 0 < normAt M h :=
  norm_pos _ ⟨(ehalf hh).1,(ehalf hh).2.le⟩

theorem probability (M : Model) (u : ℕ) :
    weigh M.p M.h (fun _ : M.Tape => rare M u) ≤ 2*shrink M u := by
  rw [← Refresh.assess_eq M.hL M.hp M.n (fun _ B => rare M u B),Ports.assess]
  refine (div_le_div_of_nonneg_right (probs (schedule M.hL M.hp M.n) M.field
    (4*smallRate u*M.V)) (normAt_pos M M.field).le).trans_eq ?_
  simp only [shrink,normAt,Revelation.norm]
  ring

theorem rare_cost (M : Model) (u : ℕ) :
    Pointed.total M (fun x B => rare M u B * gain M.z (panel M.p x B)) ≤
      32*shrink M u*halfGain M := by
  let F (l : Bridge.Strip M.L) (B : Finset M.Grid) := rare M u B * gain M.z (Matrix.of fun i j =>
    Switches.avg (fun _ => M.p) fun y : Page M.L M.n =>
      raw (play (renew B l (logbook y))) B i j)
  have he : (fun i => F (Arch.tape M.L M.hp M.n i)) =
      (fun i B => rare M u B * (schedule M.hL M.hp M.n).value M.z i B) := by
    funext i B
    change _ = _ * gain _ ((schedule M.hL M.hp M.n).layerAt i B)
    rw [renewed]
  change weigh M.p M.h (fun x : M.Tape => F (logbook x)) / M.V ≤ _
  rw [← Refresh.assess_eq M.hL M.hp M.n F,he,Ports.assess]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (costs (schedule M.hL M.hp M.n) M.field (4*smallRate u*M.V))
    (normAt_pos M M.field).le) M.Vpos.le).trans_eq ?_
  rw [halfGain,sampleGain,dite_eq_left M.hp,Ports.assess,shrink,normAt,normAt]
  have hp := (normAt_pos M (half_pos M.field)).ne'
  unfold normAt Revelation.norm at hp
  unfold Revelation.norm Model.V
  field_simp

end Dyson.Core.Exception
