module
public import Dyson.Crossing.Far

@[expose] public section
noncomputable section
namespace Dyson.Crossing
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
open Dyson.Pause (inner outer layer steps clipAt sideWind localSum both)
open Dyson.Shell (occupied second disks)
attribute [local irreducible] Geometry.ball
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
variable {m₀ : ℕ} {a₀' : Play L}

def spill (μ : Mesh L) (s : ℝ) (m : ℕ) (y : Site L) (a : Play L) :=
  Ledger.one (¬ Shield μ y s a) * (wind μ a.2 (a.1.take m) y^2 + Pause.upper s (inner s))

theorem spill_nn (μ : Mesh L) (s : ℝ) (m : ℕ) (y : Site L) (a : Play L) :
    0 ≤ spill μ s m y a := mul_nonneg (one_nn _)
      (add_nonneg (sq_nonneg _) (Pause.upper_pos ..).le)

theorem bad (μ : Mesh L) (s : ℝ) (m : ℕ) (y : Site L) (a : Play L)
    (hs : ¬ Shield μ y s a) :
    |cross μ m y a - picture μ s y a| ≤ spill μ s m y a + spill μ s m y (a.1.reverse,a.2) := by
  have hr : ¬ Shield μ y s (a.1.reverse,a.2) := by
    simp only [Shield,List.reverse_reverse,reflect_hits] at hs ⊢;tauto
  simp only [spill,Ledger.one,ite_eq_left hs,ite_eq_left hr,one_mul]
  apply (abs_sub ..).trans;apply (add_le_add (le_refl _) (picture_le ..)).trans
  rw [cross,abs_mul]
  have ht := Pause.upper_pos s (inner s)
  generalize wind μ a.2 (a.1.take m) y = X
  generalize wind μ a.2 (a.1.reverse.take m) y = Y
  nlinarith only [ht,sq_abs X,sq_abs Y,sq_nonneg (|X|-|Y|),sq_nonneg X,sq_nonneg Y]

def spillCost (C s : ℝ) :=
  √(risk C s)*√(Palm.charge s 4)+risk C s*Pause.upper s (inner s)

theorem spill_fast (hc : 0 < C) : Fast (spillCost C) :=
  ((risk_fast hc).root.mul (charge_size 4).root).sum ((risk_fast hc).mul Pause.upper_size)

theorem spill_mean (hc : Clean G₁ hh C) (hs : Ready s) (m : ℕ) (y : Site L) :
    G₁.lot hh (spill G₁.p s m y) ≤ spillCost C s := by
  have h := Palm.plain hc hs m
  have hp : G₁.lot hh (fun a => Ledger.one (¬ Shield G₁.p y s a)^2) ≤ risk C s := by
    apply le_trans _ (hc.safe y);apply Avg.mono;intro a;unfold Ledger.one;split <;> simp
  have hv : G₁.lot hh (fun a => (wind G₁.p a.2 (a.1.take m) y^2)^2) ≤ Palm.charge s 4 := by
    apply le_trans _ (h.bill y 4);apply Avg.mono;intro a
    rw [← pow_mul,← Even.pow_abs (show Even (2*2) by decide),one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (Speed.wind_bound ..) _
  apply le_trans _ (add_le_add (Shelves.schwarz _ _ _ hp hv)
    (mul_le_mul_of_nonneg_right (hc.safe y) (Pause.upper_pos s (inner s)).le))
  rw [← Avg.mul,← Avg.add];apply Avg.mono;intro a
  rw [spill,mul_add]

end Dyson.Crossing
