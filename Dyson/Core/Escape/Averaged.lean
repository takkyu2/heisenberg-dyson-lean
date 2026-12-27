module
public import Dyson.Core.Escape.Shift

@[expose] public section
noncomputable section
namespace Dyson.Core.Escape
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
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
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
variable {e : Step M}

def charge (A : Pointed.Field) (W : Plan n) (M : Model) :=
  Traverse.law M n fun x => (A M (endAt M n x)-A M x.1)*Probe.read W x

theorem average (h : boundedRange W r) (R : ℕ) (A : Pointed.Field) (M : Model) :
    vol R * charge A W M =
    (∑ v ∈ cube 0 R, bracket (Smooth.inc v A) (start W) M) -
    ∑ v ∈ cube 0 (R+r), bracket (Smooth.inc v A) (rewind n (seek W R v)) M := by
  rw [charge,← Avg.scale]
  simp only [relocate h R,Avg.sub,Avg.sum]
  apply congrArg₂ (· - ·)
  · exact sum_congr rfl fun v _ => start_prod (Extension.diff v (A M)) W
  exact sum_congr rfl fun v _ => end_prod (Extension.diff v (A M)) (seek W R v)

theorem sum_le (R : ℕ) (δ : Contrast φ) (g : Point → Data)
    (h : ∀ v, near 0 v R → |δ (g v)| ≤ C) :
    |δ (fun M => ∑ v ∈ cube 0 R, g v M)| ≤ vol R*C := by
  rw [δ.sum,← card_real (0:Point) R,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => h i (mem_cube.mp hi))

theorem sum_charge (H : Fine s φ) (h : Local φ W) (hc : Bound W C) (hC : 0 < C)
    (hr : boundedRange W r) (R : ℕ)
    (hu : ∀ v, near 0 v (R+r) → Smooth.Small δ (Smooth.inc v A) X) :
    vol R*|δ (charge A W)| ≤ (vol R+vol (R+r))*(X*C) := by
  rw [← abs_of_pos (vol_pos R),← abs_mul,← δ.scale,
    funext (average hr R A),δ.sub,abs_of_pos (vol_pos R),add_mul]
  apply (abs_sub ..).trans
  exact add_le_add (sum_le R δ _ (fun v hv => (hu _ (hv.mono (by omega))).bounded
    (h.start H) hC (fun _ a => hc.start _)))
    (sum_le (R+r) δ _ (fun v hv => (hu _ hv).bounded
      ((seek_local h R v).rewind H) hC (fun _ a => (seek_bound hc R v).rewind _)))

theorem volume_le (R j : ℕ) :
    vol (R+j*R) ≤ ((j:ℝ)+1)^3 * vol R := by
  unfold vol
  rw [← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem sublinear (H : Fine s φ) (h : Smooth.Sublinear δ A)
    (j : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ n (W : Plan n), Local φ W → Bound W (C*R) →
      boundedRange W (j*R) → |δ (charge A W)| ≤ ε * (R:ℝ)^2 := by
  let D := (1+((j:ℝ)+1)^3) * ((1+j)*C)
  have hd : 0 < D := by unfold D;positivity
  have ht : Tendsto (fun R : ℕ => R+j*R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_add_right R _) tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (h (ε/D) (by positivity))]
    with R hr hm n W hw hb hg
  apply le_of_mul_le_mul_left _ (vol_pos R)
  apply (sum_charge H hw hb (by positivity) hg R hm).trans
  push_cast
  apply (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (volume_le R j)) (by positivity)).trans
  apply le_of_eq
  field_simp
  unfold D;ring

end Dyson.Core.Escape
