module
public import Dyson.Core.Enclosure.Charge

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
open Bridge (tariff blockSize openFloor shortTime short_unit open_pos)
open Islands (allowance clean)
variable {ρ : ℝ}

def toll (s : ℝ) (m r : ℕ) := 1+10*priceAt s m r

theorem toll_pos (s : ℝ) (m r : ℕ) : 0 < toll s m r :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (priceAt_nn ..))

structure Safe (s : ℝ) (m k r : ℕ) (C ρ : ℝ) (a : Root M) : Prop where
  booked : Booked s m k M
  band : ∃ j, circle m j ≤ r ∧ Band m k j a
  localDiag : Extension.localSum r diag a ≤ C
  pos : 0 ≤ ρ
  low : priceAt s m r*ρ < 1
  close : ((1-M.z)+toll s m r*ρ)*C < 1

theorem Safe.well (h : Safe s m k r C ρ a) : Shelves.Well m k a := by
  obtain ⟨_,_,ha⟩ := h.band;exact ha.well

theorem Safe.inside (h : Safe s m k r C ρ a) :
    near 0 (Extension.arrow m k M a) r := by
  obtain ⟨j,hj,ha⟩ := h.band
  exact ha.arrow_near.mono (by unfold circle at hj;omega)

theorem Safe.support (h : Safe s m k r C ρ a) (hb : Binary F)
    (hf : Light a F r ρ) (hi : a.i ∉ a.B) :
    F a = F (Extension.stop m k a) := by
  by_contra hn
  obtain ⟨j,hj,ha⟩ := h.band
  have he : (part m k a F).Nonempty :=
    ⟨a.i,mem_part.mpr ⟨hi,⟨0,.inl rfl,by simp⟩,hn⟩⟩
  apply not_le.mpr h.close
  refine leaks a he (fun _ hu => (mem_part.mp hu).1) ?_
    (mul_nonneg (toll_pos ..).le h.pos) ?_
  · apply le_trans _ h.localDiag
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_ball.mpr (far_inside ha hj hi)) (fun i _ _ => diag_nn _)
  intro i hi
  apply (boundary h.booked ha hb hi).trans
  rw [toll,add_mul,one_mul,mul_assoc]
  exact add_le_add (hf i (far_inside ha hj hi))
    (mul_le_mul_of_nonneg_left (allowance_sq hf h.pos hj s) (by norm_num))

theorem Safe.neighbor (h : Safe s m k r C ρ a) (hb : Binary F)
    (hf : Light a F r ρ) (hv : near 0 v 1) :
    F (Extension.stop m k (a.shift v)) = F (Extension.stop m k a) := by
  obtain ⟨j,hj,ha⟩ := h.band
  have ht : |Extension.diff v (Extension.extend m k F) a| ≤ Islands.allowance s m j F a :=
    Extension.diff_bound h.booked ha hv F
  have hw : Shelves.Well m k (a.shift v) := h.well
  rw [Extension.diff,Extension.extend,Extension.extend,ite_eq_left hw,ite_eq_left h.well] at ht
  apply level hb
  apply ht.trans_lt
  nlinarith only [(allowance_sq hf h.pos hj s).trans_lt h.low,
    sq_nonneg (Islands.allowance s m j F a-1)]

end Dyson.Core.Enclosure
