module
public import Dyson.Core.Tie.Paid

@[expose] public section
noncomputable section
namespace Dyson.Core.Tie
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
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
variable {τ : ℝ} {u : Point}

abbrev Event := (M : Model) → Root M → Prop
structure Gate (φ : Filter Model) (P : Event) (A : Pointed.Field) : Prop where
  get : ∃ B, Visible φ B ∧ (∀ M a, B M a ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ M a, P M a → B M a = 1) ∧ Paid φ (fun M a => A M a * B M a)

variable {P Q : Event}

theorem Gate.weaken (h : Gate φ P A) (he : ∀ M a, Q M a → P M a) :
    Gate φ Q A := by
  obtain ⟨B,hB,hb,hu,hp⟩ := h.get
  exact ⟨B,hB,hb,fun M a ha => hu M a (he M a ha),hp⟩

theorem Gate.empty (φ : Filter Model) (A : Pointed.Field) :
    Gate φ (fun _ _ => False) A :=
  ⟨(fun _ _ => 0),Visible.const _,fun _ _ => ⟨le_rfl,zero_le_one⟩,
    fun _ _ h => h.elim,by simp only [mul_zero];exact Paid.zero⟩

theorem Gate.zero (φ : Filter Model) (P : Event) :
    Gate φ P (fun _ _ => 0) :=
  ⟨(fun _ _ => 1),Visible.const _,fun _ _ => ⟨zero_le_one,le_rfl⟩,
    fun _ _ _ => rfl,by simp;exact Paid.zero⟩

theorem Gate.union (h : Gate φ P A) (k : Gate φ Q A) :
    Gate φ (fun M a => P M a ∨ Q M a) A := by
  obtain ⟨U,hu,hu',hu1,hp⟩ := h.get
  obtain ⟨V,hv,hv',hv1,hq⟩ := k.get
  refine ⟨_,hu.add (hv.mul ((Visible.const 1).sub hu)),?_,?_,?_⟩
  · intro M a;obtain ⟨h1,h2⟩ := hu' M a;obtain ⟨h3,h4⟩ := hv' M a
    refine ⟨add_nonneg h1 (mul_nonneg h3 (sub_nonneg.mpr h2)),?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h2)]
  · intro M a h;rcases h with h|h
    · simp [hu1 M a h]
    simp [hv1 M a h]
  simp only [mul_add,← mul_assoc]
  exact hp.add (hq.scale ((Visible.const 1).sub hu))

theorem Gate.add (h : Gate φ P A) (k : Gate φ P B) :
    Gate φ P (fun M a => A M a + B M a) := by
  obtain ⟨U,hu,hu',hu1,hp⟩ := h.get
  obtain ⟨V,hv,hv',hv1,hq⟩ := k.get
  refine ⟨_,hu.mul hv,fun M a => ⟨mul_nonneg (hu' M a).1 (hv' M a).1,
    mul_le_one₀ (hu' M a).2 (hv' M a).1 (hv' M a).2⟩,
    fun M a h => by simp [hu1 M a h,hv1 M a h],?_⟩
  simp only [add_mul,← mul_assoc,mul_right_comm (B _ _) (U _ _)]
  exact (hp.scale hv).add (hq.scale hu)

theorem Gate.neg (h : Gate φ P A) :
    Gate φ P (fun M a => -A M a) := by
  obtain ⟨U,hu,hu',hu1,hp⟩ := h.get
  exact ⟨_,hu,hu',hu1,by simp only [neg_mul];exact hp.neg⟩

theorem Gate.finite {ι : Type} (D : Finset ι) (p : ι → Event)
    (h : ∀ i ∈ D, Gate φ (p i) A) :
    Gate φ (fun M a => ∃ i ∈ D, p i M a) A := by
  induction D using Finset.induction_on with
  | empty => simp only [notMem_empty,false_and,exists_false];exact empty φ A
  | @insert i D hi ih =>
    have hu := (h i (mem_insert_self ..)).union (ih fun _ hg => h _ (mem_insert_of_mem hg))
    apply hu.weaken
    simp

theorem Gate.replace (h : Gate φ P A) (q : Event)
    (hq : Visible φ (fun M a => Ledger.one (q M a)))
    (he : ∀ M a, q M a → A M a = B M a) :
    Gate φ (fun M a => q M a ∧ P M a) B := by
  obtain ⟨U,hu,hu',hu1,hp⟩ := h.get
  refine ⟨_,hu.mul hq,fun M a => ⟨mul_nonneg (hu' M a).1 (Ledger.one_nn _),
    mul_le_one₀ (hu' M a).2 (Ledger.one_nn _) (Ledger.one_le _)⟩,
    fun M a h => by simp [hu1 M a h.2,Ledger.one,h.1],?_⟩
  have ht : (fun M a => B M a * (U M a * Ledger.one (q M a))) =
      fun M a => A M a * U M a * Ledger.one (q M a) := by
    funext M a;unfold Ledger.one;split
    next h => rw [he M a h,mul_assoc]
    simp
  rw [ht];exact hp.scale hq

end Dyson.Core.Tie
