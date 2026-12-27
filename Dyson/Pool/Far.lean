module
public import Dyson.Pool.Shield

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
variable {F G H : Local C} {P Q : Event C}

def toll (R : ℕ) := Geometry.vol R * massAt R^2
theorem toll_ge (R : ℕ) : 1 ≤ toll R :=
  one_le_mul_of_one_le_of_one_le (Bridge.vol_one _) (one_le_pow₀ (mass_one _))

theorem guard_grad {a : T.Law} {x y i : T.Point} (h : Near x i R) (he : Near i y 1) :
    |raised T (a,i)-raised T (a,y)| ≤ massAt R^2 * guardAt T (a,x) := by
  apply (local_grad he).trans
  have ht := cap_at (a:=a) (T:=T) stock_meter.nn h
  have hu := cap_at (a:=a) (T:=T) (cap_nn pos_energy) h
  have hp := (mass_pos R).le
  have h1 := ht.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) hp)
  exact (mul_le_mul h1 hu (cap_nn pos_energy ..) ((stock_meter.nn ..).trans h1)).trans_eq
    (by unfold guardAt factorAt basic;ring)

theorem guard_far {a : T.Law} {x y : T.Point} (h : Near x y R) :
    |raised T (a,x)-raised T (a,y)| ≤ toll R * guardAt T (a,x) := by
  obtain ⟨v,hv,he⟩ := Bridge.lift_in (c:=Geometry.point x)
    (by rwa [proj_point] : Near (proj T.L (Geometry.point x)) y R)
  have hw : Walk (Geometry.side (Geometry.point x) R (fun _ => True)) (Geometry.point x) v :=
    (walk_box (near_self _ _) hv).mono (fun _ hi => ⟨hi,trivial⟩)
  have hp := guard_nn T (a,x)
  have ht := Bridge.path_bound (f:=fun w => raised T (a,proj T.L w)) hw
    (mul_nonneg (sq_nonneg (massAt R)) hp) (by
      intro i j hi _ _ _ hij
      exact guard_grad (by simpa only [proj_point] using project_near T.L hi)
        (project_near T.L hij.short))
  rwa [proj_point,he,← mul_assoc] at ht

theorem toll_size {J : ℝ → ℕ} (h : Size p (fun s => (J s:ℝ))) (hp : 0 ≤ p) :
    Size (15*p) (fun s => toll (J s)) := by
  have hv := vol_size hp h
  have ht := ((((Size.const 1).weaken hp).sum h).pow 6).pow 2
  exact (hv.mul ht).weaken (by push_cast;linarith)

theorem guard_mean : Poly (fun T : World C => T.mean (guardAt T)) := by
  apply ((stock_factor.moment 2).root.mul basic_rate.root.poly).computed
    (fun T => Avg.ge _ (guard_nn T))
  intro T;exact schwarz _ (factorAt T) (basic T) le_rfl le_rfl

theorem guard_rare (h : Rare P) (k : Stock F) :
    Small (fun T u => one (P T u)*(F T u*guardAt T u)) := by
  have hm := small_pair (F:=fun T u => one (P T u)*(F T u*factorAt T u))
    (G:=basic) (h.mom (k.mul stock_factor) 2 (by decide)) basic_rate.poly
  simpa only [guardAt,mul_assoc] using hm

theorem guard_swift (k : Stock F) (hx : Swift X) :
    Small (fun T u => X T*(F T u*guardAt T u)) := by
  have ht := (k.mul stock_factor).moment 2
  have he : Swift (fun T => T.mean fun u => (X T*(F T u*factorAt T u))^2) := by
    simp only [mul_pow (X _),Avg.scale]
    simpa only [sq] using (hx.mul hx.poly).mul ht
  have hm := small_pair (F:=fun T u => X T*(F T u*factorAt T u)) (G:=basic)
    he basic_rate.poly
  simpa only [guardAt,mul_assoc] using hm

end Dyson.Pool
