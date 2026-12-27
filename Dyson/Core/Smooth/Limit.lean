module
public import Dyson.Core.Smooth.Reduce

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

theorem bracket_distance (A B : Pointed.Field) {G : Pointed.Field} (h : UnitTest φ G) (M : Model) :
    |bracket B G M - bracket A G M| ≤ dev B A M := by
  unfold bracket dev
  apply (M.pool.difference ..).trans
  apply M.pool.mono;intro a
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.bound ..)

theorem inc_sub (v : Point) (A B : Pointed.Field) :
    bracket (inc v A) B = fun M => bracket A (trans (-v) B) M - bracket A B M := by
  funext M;simp only [bracket,inc,Extension.diff,Probe.trans,sub_mul,Avg.sub,Journey.pool_back]

theorem compare (δ : Contrast φ) (hab : ∀ᶠ M in φ, dev B A M ≤ C)
    (v : Point) {G : Pointed.Field} (h : UnitTest φ G) :
    |δ (bracket (inc v A) G)| ≤ |δ (bracket (inc v B) G)| + 4*C := by
  have ht : |δ (bracket (inc v B) G) - δ (bracket (inc v A) G)| ≤ 2*(C+C) := by
    rw [← δ.sub,inc_sub,inc_sub]
    apply δ.le
    filter_upwards [hab] with M hm
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add
      ((bracket_distance A B (h.shift _) M).trans hm)
      ((bracket_distance A B h M).trans hm))
  have he := abs_sub_le (δ (bracket (inc v A) G)) (δ (bracket (inc v B) G)) 0
  simp only [sub_zero] at he
  rw [abs_sub_comm] at ht
  linarith

def Sublinear (δ : Contrast φ) (A : Pointed.Field) :=
  ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ v, near 0 v R → Small δ (inc v A) (ε * R)

theorem sublinear (hs : Bracket s m) (H : FieldLaw.Ordered s) (δ : Contrast (together hs))
    (ha : ∀ᶠ M in together hs, Journey.Slope (A M) X) :
    Sublinear δ A := by
  intro ε he
  have hp : 0 < ε/6 := by positivity
  obtain ⟨B,C,-,hb,hl⟩ := reduce hs H δ ha hp (cube 0 1) (fun _ h => mem_cube.mp h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*C/ε))] with R hr v hv G hg
  apply (compare δ (hb.mono fun _ h => h.2) v hg).trans
  have ht := telescope hl hp v G hg
  have hx : (taxi v 0:ℝ) ≤ 3*R := by exact_mod_cast taxibound hv.symm
  have he' := (div_le_iff₀ he).mp hr
  linarith only [he',ht,mul_le_mul_of_nonneg_right hx he.le]

theorem Small.bounded (h : Small δ A X) (hB : Observable φ B) (hC : 0 < C)
    (hb : ∀ M a, |B M a| ≤ C) : |δ (bracket A B)| ≤ X*C := by
  let D : Pointed.Field := fun M a => B M a/C
  have hd : UnitTest φ D := by
    refine ⟨lips hB (fun x => x/C) (inv_pos.mpr hC) ?_,?_⟩
    · intro x y;rw [← sub_div,abs_div,abs_of_pos hC,div_eq_mul_inv,mul_comm]
    intro M a;unfold D;rw [abs_div,abs_of_pos hC]
    exact div_le_one_of_le₀ (hb ..) hC.le
  have hh := h D hd
  have he : bracket A D = fun M => bracket A B M/C := by
    funext M;simp only [bracket,D,← mul_div_assoc,Avg.div]
  rwa [he,δ.div,abs_div,abs_of_pos hC,div_le_iff₀ hC] at hh

end Dyson.Core.Smooth
