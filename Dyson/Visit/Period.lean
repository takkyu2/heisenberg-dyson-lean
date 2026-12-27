module
public import Dyson.Visit.Source

@[expose] public section
noncomputable section
namespace Dyson.Visit
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃ green step)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry (Near Point)
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {v p q u : Cubic.Site} {f g : Cubic.Site → ℝ}
variable {A T : Finset Cubic.Site}

def triple (v : Point) : Cubic.Site := (v 0,v 1,v 2)

@[simp] theorem ptr_triple (v : Point) : ptr (triple v) = v := by
  funext i;fin_cases i <;> rfl

def region (R : ℕ) := (Geometry.cube 0 R).image triple

theorem near_rep (h : Near x y R) : ∃ p ∈ region R, reduce L p = x-y := by
  obtain ⟨v,hv,h⟩ := Geometry.near_iff.mp h.symm
  refine ⟨triple v,mem_image.mpr ⟨v,Geometry.mem_cube.mpr hv,rfl⟩,?_⟩
  rw [Bloch.reduce,ptr_triple,← h];abel

def localize (L : ℕ) (f : Cubic.Site → ℝ) (z : Site L) : ℝ :=
  if h : ∃ p, 2*rad p < L ∧ reduce L p = z then f h.choose else 0

theorem localize_at (hl : 2*rad p < L) (f : Cubic.Site → ℝ) :
    localize L f (reduce L p) = f p := by
  have h : ∃ q, 2*rad q < L ∧ reduce L q = reduce L p := ⟨p,hl,rfl⟩
  rw [localize,dite_eq_left h,smaller (by linarith only [hl,h.choose_spec.1]) h.choose_spec.2]

theorem localize_nonzero (hn : localize L f x ≠ 0) :
    ∃ p, f p ≠ 0 ∧ reduce L p = x := by
  unfold localize at hn
  split at hn
  next h => exact ⟨h.choose,hn,h.choose_spec.2⟩
  contradiction

theorem rad_sub (p q : Cubic.Site) : rad (p-q) ≤ rad p+rad q := by
  simpa only [sub_eq_add_neg,rad_neg] using rad_add p (-q)

theorem inc_displace (hL : 3 ≤ L) (h : reduce L p = x-y) (c : Tick L) :
    let q := p+inc c x-inc c y
    rad q ≤ rad p+2 ∧ reduce L q = swap c x-swap c y := by
  dsimp only
  refine ⟨(rad_sub _ _).trans ?_,?_⟩
  · linarith only [rad_add p (inc c x),rad_inc hL c x,rad_inc hL c y]
  rw [reduce_sub,reduce_add,h,← to_dest hL c x,← to_dest hL c y];abel

theorem localize_step (μ : Mesh L) (hf : reduce L p = x-y) (hxy : x ≠ y)
    (hl : 2*rad p + 4 < L) (f : Cubic.Site → ℝ) :
    μ.atom (fun c => localize L f (swap c x-swap c y)) =
    f p + μ.d * (12*(step f p-f p)) := by
  have hn : reduce L p ≠ reduce L 0 := by rw [hf,Bloch.reduce_zero];exact sub_ne_zero.mpr hxy
  have hp : p ≠ 0 := fun e => hn (congrArg _ e)
  have hh : size p 0 < L := by rw [size,rad_zero];linarith only [hl,rad_nn p]
  rw [show (fun c => localize L f (swap c x-swap c y)) =
      (fun c => f ((p+inc c (y+reduce L p))-(0+inc c (y+reduce L 0)))) from ?_]
  · change couple μ y (fun a b => f (a-b)) p 0 = _
    rw [couple_eq μ y _ hn hh,Collision.evolve,Cubic.twoTag_relative p 0 hp f,sub_zero]
  funext c
  rw [show y+reduce L p=x by rw [hf];abel,Bloch.reduce_zero,add_zero,zero_add]
  obtain ⟨hr,he⟩ := inc_displace μ.wide hf c
  rw [← he,localize_at (by linarith only [hl,hr])]

structure Barrier (L R : ℕ) [NeZero L] (C ε : ℝ) (g : Site L → ℝ) : Prop where
  small : ∀ x, 1 ≤ g x ∧ g x ≤ C
  loss : ∀ μ : Mesh L, ∀ x y, x ≠ y →
    μ.atom (fun c => g (swap c x-swap c y)) ≤ g (x-y) + μ.d * (ε - one (Near x y R))

theorem Compact.lift (hf : Compact (region R) C ε f) (he : 0 < ε)
    (hl : ∀ p, p ∈ region R ∨ f p ≠ 0 → 2*rad p+8 < L) :
    Barrier L R (1+C) ε (fun z => 1+localize L f z) := by
  constructor
  · intro z
    have := hf.small 0
    rw [localize]
    split
    next h => exact ⟨le_add_of_nonneg_right (hf.small _).1,add_le_add_right (hf.small _).2 1⟩
    simp;linarith
  intro μ x y hxy
  rw [Avg.add,Avg.const]
  by_cases hh : ∃ p, reduce L p = x-y ∧ 2*rad p+4 < L
  · obtain ⟨p,hp,hp'⟩ := hh
    rw [localize_step μ hp hxy hp',show localize L f (x-y) = f p by
      rw [← hp];exact localize_at (by linarith only [hp']) _]
    have hn : p ≠ 0 := by rintro rfl;rw [Bloch.reduce_zero] at hp;exact hxy (sub_eq_zero.mp hp.symm)
    have hk : one (Near x y R) ≤ one (p ∈ region R) := by
      by_cases h : Near x y R
      · obtain ⟨q,hq,eq⟩ := near_rep h
        have hq' := hl q (.inl hq)
        have heq := smaller (by linarith only [hp',hq']) (hp.trans eq.symm)
        rw [heq]; simp [one,hq,h]
      simpa [one,h] using one_nn (p ∈ region R)
    rw [← add_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hk,hf.source _ hn]) μ.nn) _
  have hz : ¬ Near x y R := by
    intro h
    obtain ⟨q,hq,eq⟩ := near_rep h
    exact hh ⟨q,eq,by linarith only [hl q (.inl hq)]⟩
  have hy : localize L f (x-y) = 0 := by
    by_contra h
    obtain ⟨p,hp,e⟩ := localize_nonzero h
    exact hh ⟨p,e,by linarith only [hl p (.inr hp)]⟩
  have heq (c : Tick L) : localize L f (swap c x-swap c y) = 0 := by
    by_contra h
    obtain ⟨p,hp,e⟩ := localize_nonzero h
    obtain ⟨hr,eq⟩ := inc_displace μ.wide e c
    rw [swap_swap,swap_swap] at eq
    exact hh ⟨_,eq,by linarith only [hr,hl p (.inr hp)]⟩
  simp only [hy,heq,Avg.const,one,ite_eq_right hz,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg μ.nn he.le)

theorem barriers (R : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∃ g, Barrier (side k) R C ε g := by
  obtain ⟨C,hC,h⟩ := compact (region R)
  refine ⟨1+C,by linarith,fun ε he => ?_⟩
  obtain ⟨f,hf⟩ := h ε he
  obtain ⟨b,hb⟩ := (((region R).finite_toSet.union hf.support).image
    (fun p => 2*rad p+8)).bddAbove
  filter_upwards [side_limit.eventually (eventually_gt_atTop b)] with k hk
  exact ⟨_,hf.lift he (fun p hp => lt_of_le_of_lt (hb ⟨p,hp,rfl⟩) hk)⟩

end Dyson.Visit
