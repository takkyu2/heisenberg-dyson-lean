module
public import Dyson.Pool.World

@[expose] public section
noncomputable section
namespace Dyson.Pool
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp Dyson.Link
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open Dyson.Growth (radius factor Size Fast dust)
open Dyson.Ramp (width)
open Dyson.Link (span charge row)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
attribute [local irreducible] Geometry.ball
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {e : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v E : Site L → ℝ} {z : ℝ} {α : Type}
variable {T : World C} {u : Spot T} {X Y Z : World C → ℝ}

def cold (C : ℝ) : Filter (World C) := comap World.s atTop

theorem colder (C : ℝ) : Tendsto World.s (cold C) atTop := tendsto_comap

def Rate (p : ℝ) (X : World C → ℝ) : Prop :=
  ∃ f, Size p f ∧ ∀ᶠ T in cold C, |X T| ≤ f T.s

def Poly (X : World C → ℝ) : Prop := ∃ p, Rate p X
def Swift (X : World C → ℝ) : Prop := ∀ p, Rate p X

theorem Rate.of_size {G : ℝ → ℝ} (h : Size p G) :
    Rate p (fun T : World C => G T.s) :=
  ⟨_,h.abs,Eventually.of_forall fun _ => le_rfl⟩

theorem Rate.bound (h : Rate p X) (he : p < b) :
    ∀ᶠ T in cold C, |X T| ≤ T.s^b := by
  obtain ⟨f,hf,ht⟩ := h
  filter_upwards [ht,(colder C).eventually (hf.bound he)] with T hi hj using hi.trans hj

theorem Rate.weaken (h : Rate p X) (he : p ≤ q) : Rate q X := by
  obtain ⟨f,hf,ht⟩ := h;exact ⟨f,hf.weaken he,ht⟩

theorem Rate.poly (h : Rate p X) : Poly X := ⟨_,h⟩

theorem Rate.mono (h : Rate p X) (he : ∀ᶠ T in cold C, |Y T| ≤ X T) : Rate p Y := by
  obtain ⟨f,hf,ht⟩ := h
  exact ⟨f,hf,(he.and ht).mono fun T h => h.1.trans ((le_abs_self _).trans h.2)⟩

theorem Rate.le (h : Rate p X) (he : ∀ T, |Y T| ≤ X T) : Rate p Y :=
  h.mono (Eventually.of_forall he)

theorem Rate.computed (h : Rate p X) (hn : ∀ T, 0 ≤ Y T) (he : ∀ T, Y T ≤ X T) :
    Rate p Y := h.le fun T => by rw [abs_of_nonneg (hn _)];exact he T

theorem Rate.congr (h : Rate p X) (he : ∀ T, X T = Y T) : Rate p Y := funext he ▸ h

theorem Rate.abs (h : Rate p X) : Rate p (fun T => |X T|) := by
  obtain ⟨f,hf,ht⟩ := h;exact ⟨f,hf,by simpa only [abs_abs] using ht⟩

theorem Rate.const (c : ℝ) : Rate 0 (fun _ : World C => c) := Rate.of_size (Size.const c)

theorem Rate.time : Rate 1 (World.s (C:=C)) := Rate.of_size Size.id

theorem Rate.sum (h : Rate p X) (k : Rate p Y) : Rate p (fun T => X T+Y T) := by
  obtain ⟨f,hf,ht⟩ := h;obtain ⟨g,hg,hu⟩ := k
  refine ⟨_,hf.sum hg,?_⟩
  filter_upwards [ht,hu] with T h₁ h₂ using (abs_add_le ..).trans (add_le_add h₁ h₂)

theorem Rate.add (h : Rate p X) (k : Rate q Y) : Rate (max p q) (fun T => X T+Y T) :=
  (h.weaken (le_max_left ..)).sum (k.weaken (le_max_right ..))

theorem Rate.mul (h : Rate p X) (k : Rate q Y) : Rate (p+q) (fun T => X T*Y T) := by
  obtain ⟨f,hf,ht⟩ := h;obtain ⟨g,hg,hu⟩ := k
  refine ⟨_,hf.mul hg,?_⟩
  filter_upwards [ht,hu] with T h₁ h₂
  rw [abs_mul];exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

theorem Rate.scale (h : Rate p X) (c : ℝ) : Rate p (fun T => c*X T) :=
  ((Rate.const c).mul h).weaken (by simp)

theorem Rate.pow (h : Rate p X) (n : ℕ) : Rate (n*p) (fun T => X T^n) := by
  induction n with
  | zero => simpa using (Rate.const (C:=C) 1)
  | succ n ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem Rate.root (h : Rate p X) : Rate (p/2) (fun T => √(X T)) := by
  obtain ⟨f,hf,ht⟩ := h
  refine ⟨_,hf.root,?_⟩
  filter_upwards [ht] with T h₁
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt ((le_abs_self _).trans h₁)

theorem Rate.div (h : Rate p X) (b : ℝ) : Rate (p-b) (fun T => X T/T.s^b) := by
  apply (h.mul (Rate.of_size (Size.rpow (-b)))).congr
  intro T;rw [rpow_neg T.positive.le,div_eq_mul_inv]

end Dyson.Pool
