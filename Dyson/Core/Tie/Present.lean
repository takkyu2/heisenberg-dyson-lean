module
public import Dyson.Core.Tie.Gate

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

def reciprocal (τ x : ℝ) := 1 / max τ x

theorem inv_le (hτ : 0 < τ) (x : ℝ) : |reciprocal τ x| ≤ 1/τ := by
  have hp := hτ.trans_le (le_max_left τ x)
  rw [reciprocal,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le hτ (le_max_left ..)

theorem inv_lips (hτ : 0 < τ) (x y : ℝ) :
    |reciprocal τ x-reciprocal τ y| ≤ (1/(τ*τ))*|x-y| := by
  have hx := hτ.trans_le (le_max_left τ x)
  have hy := hτ.trans_le (le_max_left τ y)
  unfold reciprocal
  rw [div_sub_div _ _ hx.ne' hy.ne',one_mul,mul_one,abs_div,abs_of_pos (mul_pos hx hy),
    one_div,inv_mul_eq_div]
  exact div_le_div₀ (abs_nonneg _) (by grind [abs_eq_max_neg])
    (by positivity) (mul_le_mul (le_max_left ..) (le_max_left ..) hτ.le hx.le)

def increment (v w : Point) : Pointed.Field := fun M a => value (a.shift w) - value (a.shift v)

theorem direct (H : ColdLimit s φ) (hτ : 0 < τ) (u v : Point) :
    Gate φ (fun M a => τ ≤ edge u v M a) (increment u v) := by
  have ht := edge_vis H.toFine u v
  have hi : Visible φ (fun M a => reciprocal τ (edge u v M a)) :=
    ⟨lips ht.obs _ (by positivity : 0 < 1/(τ*τ)) (inv_lips hτ),
      1/τ,by positivity,fun _ _ => inv_le hτ _⟩
  refine ⟨_,ht.mul hi,?_,?_,?_⟩
  · intro M a
    have h := hτ.trans_le (le_max_left τ (edge u v M a))
    have he : 0 ≤ edge u v M a := prob_nn ..
    simp only [reciprocal,← mul_div_assoc,mul_one]
    exact ⟨div_nonneg he h.le,div_le_one_of_le₀ (le_max_right ..) h.le⟩
  · intro M a h
    rw [reciprocal,max_eq_right h,mul_one_div,div_self (hτ.trans_le h).ne']
  have he : (fun M a => increment u v M a * (edge u v M a * reciprocal τ (edge u v M a))) =
      fun M a => Probe.trans u (edgeCost (v-u)) M a * reciprocal τ (edge u v M a) := by
    funext M a
    simp only [increment,Probe.trans,edgeCost,edge,Root.shift_shift,add_sub_cancel,← mul_assoc]
  rw [he];exact ((edgePaid H _).shift _).scale hi

def Present (τ : ℝ) (G : Graph) : Event :=
  fun M a => ∀ e ∈ G, τ ≤ edge e.1 e.2 M a

theorem connected (H : ColdLimit s φ) (hτ : 0 < τ) {G : Graph} (hl : Link G u v) :
    Gate φ (Present τ G) (increment u v) := by
  induction hl with
  | rel u v huv =>
    exact (direct H hτ u v).weaken fun _ _ h => h (u,v) huv
  | refl u =>
    rw [show increment u u = (fun _ _ => 0) by funext M a;simp [increment]]
    exact Gate.zero ..
  | symm u v _ ih =>
    rw [show increment v u = (fun M a => -increment u v M a) by
      funext M a;simp [increment]]
    exact ih.neg
  | trans u v w _ _ ih ik =>
    rw [show increment u w = (fun M a => increment u v M a + increment v w M a) by
      funext M a;unfold increment;ring]
    exact ih.add ik

theorem link_gate (H : ColdLimit s φ) (hτ : 0 < τ) (N : ℕ) (u v : Point) :
    Gate φ (fun _ a => Link (network N τ a) u v) (increment u v) := by
  let D := (((cube 0 N) ×ˢ (cube 0 N)).powerset).filter (fun G => Link G u v)
  have hh := Gate.finite D (Present τ) (fun G h => connected H hτ (mem_filter.mp h).2)
  apply hh.weaken
  intro M a h
  exact ⟨network N τ a,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),h⟩,
    fun e he => (mem_filter.mp he).2⟩

def moveDiff (x y : Tag Point) : Pointed.Field := fun M a =>
  increment (x M a) (y M a) M a

def Close (N : ℕ) (τ : ℝ) (x y : Tag Point) : Event := fun M a =>
  near 0 (x M a) N ∧ near 0 (y M a) N ∧ Link (network N τ a) (x M a) (y M a)

theorem variable_gate (H : ColdLimit s φ) (hτ : 0 < τ) (N : ℕ)
    {x y : Tag Point} (hx : Known φ x) (hy : Known φ y) :
    Gate φ (Close N τ x y) (moveDiff x y) := by
  let q (e : Point × Point) : Event := fun M a => (x M a,y M a) = e
  let P (e : Point × Point) : Event := fun M a => q e M a ∧ Link (network N τ a) e.1 e.2
  have h (e : Point × Point) : Gate φ (P e) (moveDiff x y) := by
    refine (link_gate H hτ N e.1 e.2).replace (q e)
      (flag (hx.pair hy Prod.mk) (· = e)) ?_
    intro M a he;unfold q at he;subst e;rfl
  apply (Gate.finite ((cube 0 N) ×ˢ (cube 0 N)) P (fun i _ => h i)).weaken
  intro M a ha
  exact ⟨(x M a,y M a),mem_product.mpr ⟨mem_cube.mpr ha.1,mem_cube.mpr ha.2.1⟩,rfl,ha.2.2⟩

end Dyson.Core.Tie
