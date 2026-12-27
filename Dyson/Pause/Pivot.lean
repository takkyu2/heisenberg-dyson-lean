module
public import Dyson.Pause.Cut

@[expose] public section
noncomputable section
namespace Dyson.Pause
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
open Dyson.Cubic (mode Wave mean mean_sub mean_const mode_zero intCube mode_abs mean_scale)
open Dyson.Collision (spec_nn mean_abs spectral_mono dampStep alpha discount smoothing)
open Dyson.Thermal (heat spectral)
open Dyson.Influx
open Dyson.Information (pick pick_exchange pick_eq Observable Family prior)
open Dyson.Stride (payback Close)
open Dyson.Truncate (Fine cut)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}
variable {ξ : Wave} {f₀ : Family L} {J : ℕ}

def both (μ : Mesh L) (s : ℝ) (R : ℕ) (x : Site L) (u v : Story L) :=
  ∑ y ∈ ball x R, sideWind μ s x u y*sideWind μ s x v y

def pivot (μ : Mesh L) (s : ℝ) (R n : ℕ) : Family L := fun i r =>
  let w := r.take (n+n)
  let a := w.take n
  both μ s R (dest a i) a.reverse (w.drop n)

def upper (s : ℝ) (R : ℕ) := population R * (clipAt s*clipAt s)
theorem upper_pos (s : ℝ) (R : ℕ) : 0 < upper s R := by
  have := clip_pos s;unfold upper population;positivity

theorem both_abs (μ : Mesh L) (s : ℝ) (R : ℕ) (x : Site L) (u v : Story L) :
    |both μ s R x u v| ≤ upper s R := by
  apply (abs_sum_le_sum_abs ..).trans
  have := clip_pos s
  apply le_trans _ (mul_le_mul_of_nonneg_right (room x R)
    (by positivity : 0 ≤ clipAt s * clipAt s))
  rw [← nsmul_eq_mul,← sum_const];apply sum_le_sum;intro i _
  rw [abs_mul]
  exact mul_le_mul (side_le ..) (side_le ..) (abs_nonneg _) this.le

theorem pivot_short (μ : Mesh L) (s : ℝ) (R n : ℕ) : short (n+n) (pivot μ s R n) := by
  intro i r;simp [pivot,List.take_take]

theorem shrink (n : ℕ) (B : Finset (Site L)) (r : Story L) :
    (record B r).take n = record B (r.take n) ∧
    (record B r).drop n = record (travel B (r.take n)) (r.drop n) := by
  induction n generalizing B r with
  | zero => simp [record]
  | succ n ih =>
    cases r with
    | nil => simp [record]
    | cons c r =>
      obtain ⟨h1,h2⟩ := ih (send B c) r
      simp only [record,List.take_succ_cons,List.drop_succ_cons,travel_front,h1,h2,and_self]

theorem recorded_pair (μ : Mesh L) (s : ℝ) (R : ℕ) (x : Site L) (u v : Story L) :
    both μ s R (dest (record {x} u) x) (record {x} u).reverse
      (record (travel {x} u) v) = both μ s R (dest u x) u.reverse v := by
  have ha : travel {x} u = {dest u x} := by simp [travel]
  have hb := Energy.wind_recorded μ {x} u;rw [ha] at hb
  rw [recorded u (mem_singleton_self x),ha]
  have he : wind μ {dest u x} (record {dest u x} v) = wind μ {dest u x} v := by
    unfold wind;rw [sheet_record]
  simp only [both,sideWind,hb,he]

theorem observable (μ : Mesh L) (s : ℝ) (R n : ℕ) : Observable (upper s R) (pivot μ s R n) := by
  refine ⟨fun _ _ => both_abs ..,?_⟩
  have ht (x : Site L) (r : Story L) :
      pivot μ s R n x (record {x} r) = pivot μ s R n x r := by
    simp only [pivot,(shrink (n+n) {x} r).1,(shrink n {x} (r.take (n+n))).1,
      (shrink n {x} (r.take (n+n))).2,recorded_pair]
  intro i B hi r
  rw [← ht i (record B r),Truncate.nest (singleton_subset_iff.mpr hi),ht]

end Dyson.Pause
