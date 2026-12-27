module
public import Dyson.Core.Islands.Balance

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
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
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}
variable {f g : Site L → ℝ} {D : Point → ℝ}
open Reach

theorem move_step (x : Site L) (g : Edge L × Bool) (v : Point) :
    v+addend g x = v ∨ Geometry.step v (v+addend g x) := by
  have hp (e : Edge L) : Geometry.step v (v+axisVec e) := by
    refine ⟨e.2,fun i hi => by simp [axisVec,hi], Or.inl (by simp [axisVec])⟩
  have hn (e : Edge L) : Geometry.step v (v+ -axisVec e) := by
    refine ⟨e.2,fun i hi => by simp [axisVec,hi], Or.inr (by simp [axisVec])⟩
  unfold addend
  split_ifs <;> simp [hp,hn]

def approaching (S : Region) (v : Point) :=
  v = 0 ∨ Walk (opp S) 0 v ∨ ∃ u, Walk (opp S) 0 u ∧ Geometry.step u v

theorem approaching.nearby (h : approaching S v) (hr : Refuge S j) : near 0 v (j+1) := by
  rcases h with rfl|ha|⟨u,hu,he⟩
  · exact near_self _ _
  · exact (hr _ ha).mono (by omega)
  exact (hr _ hu).trans he.short

theorem approaching.entered (h : approaching S v) (hv : ¬S v) : Walk (opp S) 0 v := by
  rcases h with rfl|ha|⟨u,hu,he⟩
  · exact .start hv
  · exact ha
  exact hu.more he hv

def encounter (p : ℝ) (i : Site L) (B : Finset (Site L)) (l : Strip L)
    (S : Region) (g : Site L → ℝ) (C : ℝ) :=
  ∀ l' l'', l=l'++l'' → ∀ v, approaching S v → S v →
    i+proj L v ∉ stopAt B l' → (carry p (stopAt B l') l'' *ᵥ g) (i+proj L v) ≤ C

theorem encounter.next {c : Edge L × Bool}
    (he : encounter p i B (c::l) S g C) : encounter p i (advance B c) l S g C := by
  intro l' l'' h
  exact he (c::l') l'' (by simp [h])

theorem contact (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (hr : J.Nodup) (hl : J.length=l.length) (u : ι → Edge L)
    (hv : approaching S v) (hx : i+proj L v ∉ B) (he : encounter p i B l S g C)
    (hh : ∀ w, D w ≤ g (i+proj L w))
    (hz : ∀ w, Walk (opp S) 0 w → D w ≤ 0) :
    Switches.avg (fun _ => p) (fun x =>
      D (v+vector (renew B l (weave u x J)) (i+proj L v))) ≤ C := by
  induction J generalizing B v l
  all_goals
    by_cases hs : S v
    · have ht := he [] _ rfl v hv hs hx
      change (carry p B _ *ᵥ g) _ ≤ _ at ht
      rw [Extension.pass p u hr hl] at ht
      apply le_trans _ ht
      apply Switches.avg_mono (fun _ => hp)
      intro x
      apply le_trans (hh _)
      rw [map_add,← add_assoc,proj_vector hL]
    have ha := hv.entered hs
  ·   have : l=[] := List.length_eq_zero_iff.mp hl.symm
      subst l
      simp only [renew,vector,add_zero,Switches.avg_const]
      exact (hz v ha).trans hc
  ·   rename_i a J ih
      obtain ⟨hi,hr⟩ := List.nodup_cons.mp hr
      cases l with
      | nil => simp at hl
      | cons c l =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        have hm (b : Bool) : Switches.avg (fun _ => p) (fun x =>
            D (v+vector (renew B (c::l) (weave u (Switches.sub a b x) (a::J)))
              (i+proj L v))) ≤ C := by
          let w := v+addend (refill B c b) (i+proj L v)
          have hw : approaching S w := by
            rcases move_step (i+proj L v) (refill B c b) v with hu|hu
            · exact Or.inr (Or.inl (by unfold w;rw [hu];exact ha))
            exact Or.inr (Or.inr ⟨v,ha,hu⟩)
          have hy : i+proj L w = Bridge.flip (refill B c b) (i+proj L v) := by
            rw [show w = _+_ from rfl,map_add,← add_assoc,proj_addend hL]
          have hf : i+proj L w ∉ advance B c := by
            rw [hy,← advance_refill B c b, Shelter.adv];exact hx
          have ht := ih hr hl hw hf he.next
          rw [hy] at ht
          have eq (x : Switches.Bits ι) :
              weave u (Switches.sub a b x) (a::J) = (u a,b)::weave u x J := by
            change (u a,Switches.sub a b x a)::weave u (Switches.sub a b x) J = _
            rw [Switches.sub_self,weave_sub _ hi]
          simp only [eq,renew,vector,← add_assoc]
          exact ht
        rw [Switches.cases_avg _ a]
        have := add_le_add (mul_le_mul_of_nonneg_left (hm false) (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_left (hm true) hp.1)
        exact this.trans (le_of_eq (by ring))

end Dyson.Core.Islands
