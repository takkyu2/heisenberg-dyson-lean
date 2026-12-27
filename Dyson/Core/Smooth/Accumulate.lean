module
public import Dyson.Core.Smooth.Algebra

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

instance joint_nonempty (hs : Bracket s m) : (together hs).NeBot := by
  constructor;intro h
  have he : ∀ᶠ _ in together hs, False := by rw [h];simp
  rw [together,eventually_sup,stage,eventually_map,Polar.outward,eventually_curry_iff,eventually_curry_iff] at he
  obtain ⟨_,hx⟩ := he.1.exists
  exact hx.exists.choose_spec.exists.choose_spec

def Small (δ : Contrast φ) (A : Pointed.Field) (ε : ℝ) :=
  ∀ B, UnitTest φ B → |δ (bracket A B)| ≤ ε

theorem signed {A : Pointed.Field} (h : ¬Small δ A ε) :
    ∃ B, UnitTest φ B ∧ ε < δ (bracket A B) := by
  unfold Small at h
  push Not at h
  obtain ⟨B,hB,hb⟩ := h
  rcases lt_abs.mp hb with ht|ht
  · exact ⟨_,hB,ht⟩
  refine ⟨_,hB.neg,?_⟩
  rw [bracket_neg,δ.scale,neg_one_mul]
  linarith

theorem reverseObs (h : Observable φ A) (j : ℕ) : Observable φ (reverse j A) := by
  have ht := sum_obs univ (fun i => trans (-boxMove j i) A)
    (fun i _ => displaced h _)
  refine lips ht (fun x => x / Fintype.card (Site (j+1)))
    (inv_pos.mpr (card_pos j)) ?_
  intro x y;rw [← sub_div,abs_div,abs_of_pos (card_pos _),div_eq_mul_inv,mul_comm]

theorem add_sq_ev (B G : Pointed.Field) (M : Model) :
    bracket (fun M a => B M a + G M a) (fun M a => B M a + G M a) M =
    bracket B B M + 2*bracket B G M + bracket G G M := by
  simp only [bracket,← Avg.add,← Avg.scale]
  apply congrArg M.pool.op;funext a;ring

theorem accumulate (hs : Bracket s m) (H : FieldLaw.Ordered s)
    (δ : Contrast (together hs)) (A : Pointed.Field) (v : Point)
    (h : ∀ j, ¬Small δ (inc v (mix j A)) ε) (n : ℕ) :
    ∃ B, Observable (together hs) B ∧ (∀ M a, |B M a| ≤ 2*n) ∧
      (∀ᶠ M in together hs, bracket B B M ≤ 6*n) ∧
      n*ε ≤ δ (bracket (inc v A) B) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0,(Pointed.constant 0).observable,by simp,?_,?_⟩
    · exact Eventually.of_forall fun M => by simp [bracket]
    have he : δ (bracket (inc v A) (fun _ _ => 0)) = 0 :=
      δ.kill ⟨0,by simp [show bracket (inc v A) (fun _ _ => 0) = fun _ => 0 from
        by funext M;simp [bracket],tendsto_const_nhds]⟩
    simp [he]
  | succ n ih =>
    obtain ⟨B,hB,hb,ht,hg⟩ := ih
    obtain ⟨j,c,hj⟩ := quiet hs H hB (1/2) (by norm_num)
    obtain ⟨U,hU,hu⟩ := signed (h j)
    let G := reverse j (centered U)
    have hG : ∀ M a, |G M a| ≤ 2 := fun _ _ => mean_abs j _ fun _ => centered_le hU ..
    have he : bracket (inc v A) G = bracket (inc v (mix j A)) U := by
      unfold G;rw [← adjoint,← inc_mix,inc_centered]
    refine ⟨fun M a => B M a + G M a,plus hB
      (reverseObs (centered_obs (joint hs H).samples hU.obs) j),?_,?_,?_⟩
    · intro M a
      exact (abs_add_le ..).trans ((add_le_add (hb M a) (hG M a)).trans_eq (by push_cast;ring))
    · filter_upwards [ht,hj] with M hm ho
      have h₁ := orth hU j B M c
      have h₂ : bracket G G M ≤ 4 := M.pool.le fun a => by
        rw [← sq];nlinarith [sq_le_sq.mpr ((hG M a).trans (le_abs_self _))]
      rw [add_sq_ev,Nat.cast_succ]
      change |bracket B G M| ≤ _ at h₁
      linarith [le_abs_self (bracket B G M)]
    rw [bracket_add,δ.add,he,Nat.cast_succ];linarith

end Dyson.Core.Smooth
