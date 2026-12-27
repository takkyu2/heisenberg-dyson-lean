module
public import Dyson.Core.Enclosure.Spans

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

structure Visible (φ : Filter Model) (A : Pointed.Field) : Prop where
  obs : Observable φ A
  bdd : ∃ C > 0, ∀ M a, |A M a| ≤ C

theorem Visible.cyl (hJ : Cyl J) : Visible φ (fromPattern J) := by
  obtain ⟨C,hC,hb⟩ := hJ.bdd
  exact ⟨hJ.observable,C,hC,fun _ _ => hb _⟩

theorem Visible.const (c : ℝ) : Visible φ (fun _ _ => c) := cyl (Pointed.constant _)

theorem Visible.local (h : Visible φ A) : Local φ (fun _ : α => A) := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  exact Local.same h.obs hC hb

theorem section_at (h : Local φ U) (l : α) : Visible φ (U l) := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  exact ⟨h.obs l,C,hC,hb l⟩

theorem Visible.shift (h : Visible φ A) (v : Point) : Visible φ (Probe.trans v A) := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  exact ⟨displaced h.obs _,C,hC,fun _ _ => hb ..⟩

theorem Visible.add (h : Visible φ A) (h' : Visible φ B) :
    Visible φ (fun M a => A M a + B M a) := section_at (h.local.add h'.local) ()

theorem Visible.sub (h : Visible φ A) (h' : Visible φ B) :
    Visible φ (fun M a => A M a - B M a) := section_at (h.local.sub h'.local) ()

theorem Visible.mul (h : Visible φ A) (h' : Visible φ B) :
    Visible φ (fun M a => A M a * B M a) := section_at (h.local.mul h'.local) ()

theorem Visible.choose {t : Tag α} (h : Known φ t) (f : α → ℝ)
    (hC : 0 < C) (hb : ∀ i, |f i| ≤ C) :
    Visible φ (fun M a => f (t M a)) := by
  refine ⟨?_,C,hC,fun M a => hb _⟩
  intro ε he
  obtain ⟨J,hJ,hj⟩ := h (ε/(C+C)) (by positivity)
  refine ⟨_,hJ.comp f,?_⟩
  filter_upwards [hj] with M hm
  have hp := (lt_div_iff₀' (by positivity : 0 < C+C)).mp hm
  rw [Watch.gap,← Avg.scale] at hp
  refine lt_of_le_of_lt (M.pool.mono fun a => ?_) hp
  unfold fromPattern Watch.liftTag Ledger.one
  split
  · rw [mul_one];exact (abs_sub ..).trans (add_le_add (hb _) (hb _))
  next h => dsimp only;rw [not_ne_iff.mp h,sub_self,abs_zero,mul_zero]

theorem flag {t : Tag α} (h : Known φ t) (p : α → Prop) :
    Visible φ (fun M a => Ledger.one (p (t M a))) :=
  Visible.choose h (fun i => Ledger.one (p i)) one_pos fun i => by rw [abs_of_nonneg (Ledger.one_nn _)];exact Ledger.one_le _

theorem free_vis (φ : Filter Model) : Visible φ (fun _ => Islands.free) := by
  have he : (fun M (a : Root M) => Islands.free a) =
      fromPattern (fun u => if u.2 0 then 1 else 0) := by
    funext M a
    by_cases h : a.i ∈ a.B <;> simp [fromPattern,stamp,Islands.free,h]
  rw [he]
  exact Visible.cyl ((mobile 0).comp (fun b => if b then 1 else 0))

theorem edge_vis (H : Fine s φ) (u v : Point) : Visible φ (edge u v) :=
  Visible.shift (A:=Probe.prob ahead (v-u)) ⟨(forward H).1 _,1,one_pos,fun M a => prob_le ..⟩ u

def Vanish (δ : Contrast φ) := ∀ S, Local φ S → δ (stepPair S) = 0

def mass (A : Pointed.Field) (M : Model) := M.pool fun a => |A M a|

structure Paid (φ : Filter Model) (A : Pointed.Field) : Prop where
  bound : ∃ C ≥ 0, ∀ᶠ M in φ, mass A M ≤ C
  cancel : ∀ δ : Contrast φ, Vanish δ → ∀ B, Visible φ B → δ (bracket A B) = 0

end Dyson.Core.Tie
