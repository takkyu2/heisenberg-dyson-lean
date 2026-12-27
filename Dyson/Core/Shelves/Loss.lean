module
public import Dyson.Core.Shelves.Screen
public import Dyson.Core.Exception.Fade

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}

def chargeAt (a : Root M) := Arc.gain M.z (panel M.p a.x a.B)

theorem chargeAt_pos (a : Root M) : 0 ≤ chargeAt a :=
  le_trans (mul_nonneg (sub_nonneg.mpr M.hz.2.le) (dist2_pos _)) (control M.hp M.hz a.closed)

theorem Booked.second (hb : Booked s m k M) :
    M.pool (fun a => chargeAt a ^2) ≤ Rough.fourthRate s * M.V^4 := by
  let F (l : Strip M.L) (B : Finset M.Grid) := (Arc.gain M.z (Matrix.of fun i j =>
    Switches.avg (fun _ => M.p) fun y : M.Tape => Arc.raw (play (renew B l (logbook y))) B i j))^2
  change M.pool (fun a => F (logbook a.x) a.B) ≤ _
  rw [atCover M (fun x => F (logbook x)),← Refresh.assess_eq M.hL M.hp M.n F M.h]
  apply le_trans _ (Rough.mean_fourth M.hL M.hp hb.time.le M.small M.hz hb.top)
  apply le_of_eq
  apply congrArg (assess _ _ ∅)
  funext i B
  change _ = (Arc.gain M.z ((Arc.schedule M.hL M.hp M.n).layerAt i B))^2
  rw [renewed]

def accident (m k : ℕ) (a : Root M) :=
  Ledger.one (failed M.L m M.n (index M.L) (M.n/k) (logbook a.x) a.B)

theorem Booked.loss (hb : Booked s m k M) (hc : Arch.Frozen m) :
    M.pool (fun a => accident m k a * chargeAt a) / M.V ≤
      √(Rough.fourthRate s * (M.V^4 * waste M.L)) := by
  have h := schwarz_sq M.pool (accident m k) chargeAt
  have ha : M.pool (fun a => accident m k a ^ 2) ≤ waste M.L := by
    simpa only [accident,Ledger.one,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)] using
      hb.fringe hc
  have hn : 0 ≤ M.pool (fun a => chargeAt a^2) := M.pool.ge fun _ => sq_nonneg _
  have hd : 0 ≤ waste M.L := le_trans (M.pool.ge fun _ => sq_nonneg _) ha
  have hu : 1 ≤ M.V := one_le_pow₀ (by exact_mod_cast (NeZero.pos M.L))
  have he := h.trans (mul_le_mul ha hb.second hn hd)
  rw [div_le_iff₀ M.Vpos]
  apply le_trans _ (le_mul_of_one_le_right (sqrt_nonneg _) hu)
  apply Real.le_sqrt_of_sq_le
  linarith only [he]

theorem lost (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (he : 0 < ε) :
    ∀ᶠ M in together hs, M.pool (fun a => Ledger.one (¬Well m k a)) ≤ ε ∧
      M.pool (fun a => Ledger.one (¬Well m k a) * chargeAt a) / M.V ≤ ε := by
  have ht := Pointed.joint hs H
  have h₁ : Tendsto (fun M => √(Rough.fourthRate s * (M.V^4 * waste M.L))) (together hs)
      (𝓝 0) := by simpa using! ((spent_zero.comp ht.toFine.side).const_mul (Rough.fourthRate s)).sqrt
  filter_upwards [booked hs hc hw H,Exception.K4 hs hc.1.1 H (half_pos he),
    (waste_zero.comp ht.toFine.side).eventually_le_const (half_pos he),
    h₁.eventually_le_const (half_pos he)] with M hb hh hm hu
  have hr : M.pool (fun a => Exception.rare M m a.B) ≤ ε/2 := by
    rw [atCover M (fun _ => Exception.rare M m)];exact hh.1
  have hd : M.pool (fun a => Exception.rare M m a.B * chargeAt a) / M.V ≤ ε/2 := by
    unfold chargeAt
    rw [atCover M (fun x B => Exception.rare M m B * Arc.gain M.z (panel M.p x B))]
    exact hh.2
  have hx (a : Root M) : Ledger.one (¬Well m k a) = Exception.rare M m a.B + accident m k a := by
    rw [Exception.outside]
    unfold Well clear accident Ledger.one
    split_ifs <;> norm_num
    all_goals grind [failed]
  simp only [hx,add_mul,Avg.add,add_div]
  exact ⟨(add_le_add hr ((hb.fringe hc).trans hm)).trans (add_halves _).le,
    (add_le_add hd ((hb.loss hc).trans hu)).trans (add_halves _).le⟩

end Dyson.Core.Shelves
