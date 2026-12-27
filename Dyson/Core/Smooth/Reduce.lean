module
public import Dyson.Core.Smooth.Stability

@[expose] public section
noncomputable section
namespace Dyson.Core.Smooth
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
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

theorem reduce (hs : Bracket s m) (H : FieldLaw.Ordered s) (δ : Contrast (together hs))
    (ha : ∀ᶠ M in together hs, Journey.Slope (A M) X) (he : 0 < ε)
    (D : Finset Point) (hd : ∀ v ∈ D, near 0 v 1) :
    ∃ B : Pointed.Field, ∃ C ≥ 0,
      (∀ᶠ M in together hs, Journey.Slope (B M) X ∧ dev B A M ≤ C) ∧
      ∀ v ∈ D, Small δ (inc v B) ε := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨A,0,le_rfl,ha.mono fun M hm => ⟨hm,by simp [dev]⟩,by simp⟩
  | @insert v D hv ih =>
    obtain ⟨B,C,hC,hb,h⟩ := ih (fun _ h => hd _ (mem_insert_of_mem h))
    obtain ⟨j,hj⟩ := one_step hs H δ (hb.mono fun _ h => h.1) (hd v (mem_insert_self ..)) he
    refine ⟨mix j B,expense j X + C,add_nonneg (expense_nn _ ha.exists.choose_spec.1) hC,?_,?_⟩
    · filter_upwards [hb] with M hm
      exact ⟨slope_mix hm.1 j,(dev_triangle _ _ _ _).trans (add_le_add (fee hm.1 j) hm.2)⟩
    intro u hu;rcases mem_insert.mp hu with rfl|hu
    · exact hj
    rw [inc_mix];exact keep _ (h u hu)

theorem telescope (h : ∀ v ∈ cube 0 1, Small δ (inc v A) ε) (he : 0 < ε) (v : Point) :
    Small δ (inc v A) (taxi v 0 * ε) := by
  intro B hB
  induction hn : taxi v 0 using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = 0
    · have hz : bracket (inc v A) B = 0 := by
        funext M;simp [bracket,inc,Extension.diff,hv,Root.shift_zero]
      rw [hz,map_zero,abs_zero];positivity
    obtain ⟨z,hs,-,ht⟩ := towards hv
    let w := v-z
    have hw : near 0 w 1 := by simpa [w,sub_eq_add_neg,add_comm] using hs.symm.short.shift (-z)
    have heq : bracket (inc v A) B =
        fun M => bracket (inc w A) (trans (-z) B) M + bracket (inc z A) B M := by
      funext M;unfold bracket Probe.trans
      rw [← Journey.pool_back _ _ z,← Avg.add]
      apply congrArg M.pool.op;funext a
      simp only [inc,Extension.diff,Root.shift_shift,w,add_sub_cancel];ring
    rw [hn] at ht
    rw [heq,δ.add]
    apply (abs_add_le ..).trans
    apply (add_le_add (h w (mem_cube.mpr hw) _ (hB.shift _)) (ih _ ht z rfl)).trans
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+taxi z 0 ≤ n by omega)) he.le

end Dyson.Core.Smooth
