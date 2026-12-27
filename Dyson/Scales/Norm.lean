module
public import Dyson.Static.End

@[expose] public section
noncomputable section
namespace Dyson.Scales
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
open Dyson.Pool
open Dyson.Core.Sweeps (steps within steps_le steps_symm steps_triangle)
open Dyson.Speed (boost bound bound_nn)
open Dyson.Cuts (jumps strike_nn)
open Dyson.Core.Islands (bottom bottom_spec bottom_small refuge)
open Dyson.Core.Watch (readAt)
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
open Dyson.Return (backAt back_stock center_bound guard_all)
open Dyson.Census (Shield Under)
open Dyson.Growth (radius_size factor_size factor_nn)
open Dyson.Link (fill ext_post)
open Dyson.Blur (middle smooth common)
open Dyson.Contact (stream)
open Dyson.Core.Dyadic (scale_pos)
open Dyson.Core.Shelter (boxAvg jump)
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (cost cost_size cost_pos)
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
variable {F G H : Local C} {P Q : Event C}
variable {u₀ v₀ : Geometry.Point} {D₀ : ℕ} {Z₀ : Finset (Site L)}
variable {a₀ : T.Law} {x₀ y₀ i₀ : T.Point} {l l' : Story T.L}
variable {a₁ : T.Law} {i₁ j₁ x₁ y₁ z₁ : T.Point}
variable {d₁ d₂ : Fin 3} {M : ℕ} [NeZero M]
variable {A D₁ D₂ J : Spot T → ℝ} {i₂ : Site 2}

def square (s : ℝ) := 128*s*cost s
def fourth (s : ℝ) := 4096*s^2*(2+8*cost s)

theorem square_size : Size (-(1/2)) square :=
  (((Size.const _).mul Size.id).mul cost_size).weaken (by norm_num)
theorem fourth_size : Size 2 fourth :=
  (((Size.const _).mul (Size.id.pow 2)).mul
    ((Size.const _).add ((Size.const _).mul cost_size))).weaken (by norm_num)

structure Current (T : World C) (J : Spot T → ℝ) : Prop where
  two : T.mean (fun u => J u^2) ≤ square T.s
  four : T.mean (fun u => J u^4) ≤ fourth T.s

def sample (M : ℕ) [NeZero M] (T : World C) (u : Spot T) := Contact.block M u.2 u.1

theorem genuine (h : M ≤ T.L) : Current T (sample M T) :=
  ⟨T.uniform fun x => (T.sample.stream M h x).1,T.uniform fun x => (T.sample.stream M h x).2⟩

def shift (x : T.Point) (D : Spot T → ℝ) (u : Spot T) := D (u.1,u.2+x)

theorem Current.shifted (h : Current T J) (x : T.Point) : Current T (shift x J) := by
  constructor
  · exact (T.shift (fun u => J u^2) x).le.trans h.two
  exact (T.shift (fun u => J u^4) x).le.trans h.four

def Dual (T : World C) (D : Spot T → ℝ) (p : ℝ) :=
  ∀ J, Current T J → |T.mean (fun u => D u * J u)| ≤ p

theorem Dual.sum (h : Dual T D₁ p) (k : Dual T D₂ q) : Dual T (D₁+D₂) (p+q) := by
  intro J hj;simp only [Pi.add_apply,add_mul,Avg.add]
  exact (abs_add_le ..).trans (add_le_add (h J hj) (k J hj))

theorem Dual.shifted (h : Dual T D₁ p) (x : T.Point) : Dual T (shift x D₁) p := by
  intro J hj
  have ht := h _ (hj.shifted (-x))
  rw [← T.shift _ x] at ht
  simpa only [shift,add_neg_cancel_right] using ht

def norm (T : World C) (D : Spot T → ℝ) := √(T.mean fun u => D u^2)
def high (T : World C) (D : Spot T → ℝ) := √(√(T.mean fun u => D u^4))

theorem norm_nn (T : World C) (D : Spot T → ℝ) : 0 ≤ norm T D := sqrt_nonneg _
theorem high_nn (T : World C) (D : Spot T → ℝ) : 0 ≤ high T D := sqrt_nonneg _

end Dyson.Scales
