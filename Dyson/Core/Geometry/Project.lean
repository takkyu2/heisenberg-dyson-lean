module
public import Dyson.Core.Geometry.Shift
public import Dyson.Core.Torus

/-! Torus metric balls, controlled lifts and injectivity on small boxes. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset

variable {L : ℕ}

def proj (L : ℕ) : Point →+ Site L where
  toFun u := fun i => (u i : ZMod L)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

def ball (x : Site L) (r : ℕ) := (cube 0 r).image fun v => x + proj L v

def Near (x y : Site L) (r : ℕ) := y ∈ ball x r

variable {x y z : Site L} {u v c : Point} {r s : ℕ}

theorem near_iff : Near x y r ↔ ∃ v, near 0 v r ∧ x + proj L v = y := by
  simp [Near,ball]

theorem project_near (L : ℕ) (h : near u v r) : Near (proj L u) (proj L v) r := by
  rw [near_iff]
  refine ⟨v-u,?_,by rw [map_sub]; abel⟩
  intro i; have := h i; simp only [Pi.sub_apply,Pi.zero_apply]; omega

theorem Near.move (h : Near x y r) (z : Site L) : Near (z+x) (z+y) r := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  exact near_iff.mpr ⟨v,hv,add_assoc _ _ _⟩

theorem Near.symm (h : Near x y r) : Near y x r := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  refine near_iff.mpr ⟨-v,?_,by rw [map_neg]; abel⟩
  intro i; have := hv i; simp only [Pi.zero_apply,Pi.neg_apply] at *; omega

theorem Near.mono (h : Near x y r) (he : r ≤ s) : Near x y s := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  exact near_iff.mpr ⟨v,hv.mono he,rfl⟩

theorem Near.trans (h : Near x y r) (k : Near y z s) : Near x z (r+s) := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  obtain ⟨u,hu,rfl⟩ := near_iff.mp k
  exact near_iff.mpr ⟨v+u,shift_in hv hu,by rw [map_add,add_assoc]⟩

@[simp] theorem Near.self (x : Site L) (r : ℕ) : Near x x r :=
  near_iff.mpr ⟨0,near_self _ _,by simp⟩

theorem ball_bound (x : Site L) (r : ℕ) : (ball x r).card ≤ (2*r+1)^3 :=
  card_image_le.trans_eq (cube_card _ _)

theorem ball_mono (x : Site L) (h : r ≤ s) : ball x r ⊆ ball x s :=
  fun _ he => Near.mono he h

theorem lift_square (hu : near c u r) (hv : near c v s) (hl : r+s < L)
    (he : proj L u = proj L v) : u = v := by
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (u i) (v i) L).mp (congrFun he i)
  by_contra hn
  have := hu i; have := hv i
  rcases lt_or_gt_of_ne hn with ht|ht
  · have := Int.le_of_dvd (show 0 < v i-u i by omega) hd; omega
  · have := Int.le_of_dvd (show 0 < -(v i-u i) by omega) (dvd_neg.mpr hd); omega

theorem proj_inj (hl : 2*r < L) (c : Point) : Set.InjOn (proj L) ↑(cube c r) :=
  fun _ hu _ hv => lift_square (mem_cube.mp hu) (mem_cube.mp hv) (by omega)

theorem lift_near (hu : near u v r) (hl : r+s < L) (h : Near (proj L u) (proj L v) s) :
    near u v s := by
  obtain ⟨w,hw,he⟩ := near_iff.mp h
  have ht := hw.shift u; rw [add_zero] at ht
  rw [lift_square hu ht hl (by rw [map_add,he])]
  exact ht

variable [NeZero L]

def point (x : Site L) : Point := fun i => (x i).val

@[simp] theorem proj_point (x : Site L) : proj L (point x) = x := by
  funext i
  change (((x i).val:ℤ) : ZMod L) = _
  simp

theorem point_bound (x : Site L) : near 0 (point x) L := by
  intro i; have := (x i).val_lt; simp only [Pi.zero_apply,point]; omega

theorem ball_all (x y : Site L) : Near x y L :=
  near_iff.mpr ⟨point (y-x),point_bound _,by rw [proj_point]; abel⟩

end Dyson.Core.Geometry
