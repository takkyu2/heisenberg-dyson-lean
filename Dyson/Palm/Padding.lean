module
public import Dyson.Palm.Mass

@[expose] public section
noncomputable section
namespace Dyson.Palm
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

def pad (r : Story L) := r.dropLast ++ [none]

theorem pad_rev (c : Tick L) (r : Story L) : pad (c::r).reverse = (none::r).reverse := by
  simp [pad]

theorem factor_front (hh : 0 ≤ h) (r : Story L) (a : Edge L) :
    Screen.density h (some a::r) ≤ 4*Screen.density h (none::r) := by
  simpa [Screen.density,dest,Gas.swap] using Ledger.phase_swap hh (dest r) a.1 (tip a)

theorem none_bound (hm : Slow μ) {f : Tick L → ℝ} (hf : ∀ c, 0 ≤ f c) :
    (1:ℝ)/2*f none ≤ μ.atom f := by
  change _ ≤ μ.pull f
  rw [Mesh.pull]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by unfold Slow at hm;linarith) (hf _))
    (mul_nonneg μ.nn (sum_nonneg fun _ _ => hf _))

theorem pivot (hm : Slow μ) (n : ℕ) (hh : 0 ≤ h) (e : Edge L) (F : Story L → ℝ)
    (hf : ∀ r, 0 ≤ F r) :
    paintLaw μ (n+1) h (fun r => flag e r.reverse/μ.d * F (pad r)) ≤
    8*paintLaw μ (n+1) h F := by
  let H := fun p : Play L => flag e p.1.reverse/μ.d * F (pad p.1)
  rw [← forget μ _ hh,← forget μ _ hh,← Rotation.reflect μ _ hh H,
    ← Rotation.reflect μ _ hh (fun p => F p.1)]
  simp only [H,List.reverse_reverse,forget μ _ hh (fun r =>
    flag e r/μ.d * F (pad r.reverse)),forget μ _ hh (fun r => F r.reverse)]
  change μ.run (n+1) (fun r => Screen.density h r*(flag e r/μ.d * F (pad r.reverse))) /
    total μ (n+1) h ≤ 8*(μ.run (n+1) (fun r => Screen.density h r*F r.reverse)/_)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (total_pos ..).le
  simp only [Mesh.front,pad_rev,flag,List.headD_cons,← Avg.scale]
  let V (c : Tick L) := μ.run n (fun r => Screen.density h (c::r)*F (c::r).reverse)
  have hv (c) : 0 ≤ V c := Avg.ge _ fun r => mul_nonneg (zero_le_one.trans (lower_one _ _)) (hf _)
  have he := none_bound hm hv
  apply le_trans (b:=4*V none)
  · have hc (c : Tick L) (r : Story L) :
        Screen.density h (c::r)*(Ledger.one (c=some e)/μ.d*F (none::r).reverse) =
          Ledger.one (c=some e)*(Screen.density h (c::r)*F (none::r).reverse/μ.d) := by ring
    simp only [hc,Avg.scale,Avg.div,at_first,mul_div_cancel₀ _ μ.hd.ne']
    unfold V;rw [← Avg.scale]
    apply Avg.mono;intro r;rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor_front hh _ _) (hf _)
  change _ ≤ μ.atom (fun c => μ.run n (fun r =>
    8*(Screen.density h (c::r)*F (c::r).reverse)))
  simp only [Avg.scale]
  change _ ≤ 8*μ.atom V
  linarith only [he]

end Dyson.Palm
