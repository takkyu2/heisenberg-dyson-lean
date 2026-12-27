module
public import Dyson.Core.Enclosure.Hold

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

theorem threshold (s : ℝ) (m r : ℕ) (C : ℝ) :
    ∃ ρ > 0, priceAt s m r*ρ < 1 ∧ (ρ+toll s m r*ρ)*C < 1 := by
  have ha : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun x : ℝ => priceAt s m r*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ha.const_mul (priceAt s m r)
  have hu : Tendsto (fun x : ℝ => (x+toll s m r*x)*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ha.add (ha.const_mul (toll s m r))).mul_const C
  exact ((Eventually.and (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0) : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x)
    ((ht.eventually (gt_mem_nhds zero_lt_one)).and
      (hu.eventually (gt_mem_nhds zero_lt_one))))).exists

theorem rarely (M : Model) (r : ℕ) (hC : 0 < C) :
    M.pool (fun a => Ledger.one (¬ Extension.localSum r diag a ≤ C)) ≤ vol r / C := by
  rw [le_div_iff₀ hC,← Avg.mul]
  have he := Extension.pool_local (M:=M) diag_nn r
  apply le_trans _ (he.trans (mul_le_of_le_one_right (vol_pos _).le (diag_le M)))
  apply M.pool.mono;intro a
  unfold Ledger.one
  split
  next h => rw [one_mul];exact (not_le.mp h).le
  rw [zero_mul];exact Extension.local_nn diag_nn _ _

theorem typical (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Shelves.Width s m k)
    (H : FieldLaw.Ordered s) (he : 0 < ε) :
    ∃ r : ℕ, ∃ C > 0, ∃ ρ > 0, ∀ᶠ M in together hs,
      M.pool (fun a => Ledger.one (¬ Safe s m k r C ρ a)) < ε := by
  obtain ⟨j,hj⟩ := Islands.clean_prob hs hc hw H (half_pos he)
  let r := circle m j
  let C := vol r / (ε/2)
  have hp := vol_pos r
  have hC : 0 < C := by unfold C;positivity
  obtain ⟨ρ,hρ,hp',hl⟩ := threshold s m r C
  refine ⟨r,C,hC,ρ,hρ,?_⟩
  filter_upwards [hj,Shelves.booked hs hc hw H,
    (z_one (joint hs H)).eventually (lt_mem_nhds (show 1-ρ < 1 by linarith))]
      with M hm hb hz
  have ht : ((1-M.z)+toll s m r*ρ)*C < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (by linarith : 1-M.z ≤ ρ)
      le_rfl) hC.le) hl
  have hr : vol r/C = ε/2 := by unfold C;field_simp
  apply lt_of_le_of_lt _ ((add_lt_add_of_lt_of_le hm.2
    ((rarely M r hC).trans_eq hr)).trans_eq (add_halves ε))
  rw [← Avg.add]
  apply M.pool.mono
  intro a
  by_cases h : clean m k (Extension.radius m j) a
  · by_cases hd : Extension.localSum r diag a ≤ C
    · obtain ⟨i,hi,ha⟩ := choose_band h
      have hsafe : Safe s m k r C ρ a := ⟨hb,⟨i,smaller hi,ha⟩,hd,hρ.le,hp',ht⟩
      simp [Ledger.one,hsafe,h,hd]
    exact (Ledger.one_le _).trans (by simp [Ledger.one,hd,h])
  exact (Ledger.one_le _).trans
    (by rw [Ledger.one,ite_eq_left h];exact le_add_of_nonneg_right (Ledger.one_nn _))

end Dyson.Core.Enclosure
