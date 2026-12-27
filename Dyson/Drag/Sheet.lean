module
public import Dyson.Grain.Band
public import Dyson.Flood.Match

@[expose] public section
noncomputable section
namespace Dyson.Drag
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

abbrev wind (μ : Mesh L) (B : Finset (Site L)) (r : Story L) := drift (sheet μ B r)
def pulse (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :=
  μ.atom fun e => increment (repl B c e) i

theorem wind_eq (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    wind μ B r i = if i ∈ B then 0 else
      μ.run r.length (fun w => gain (update B r w) i) := by
  change μ.run r.length (fun w => Arc.step (roll (update B r w)) B i) = _
  by_cases h : i ∈ B
  · simp [Arc.step,h]
  simp only [Arc.step,ite_eq_right h];rfl

theorem blocked (μ : Mesh L) (hi : i ∈ B) (r : Story L) : wind μ B r i = 0 := by
  rw [wind_eq,ite_eq_left hi]

theorem zero_row (μ : Mesh L) (hi : i ∈ B) (r : Story L) (j : Site L) :
    kernel (sheet μ B r) i j = 0 := by
  rw [Arc.kernel_apply,sheet,Matrix.of_apply]
  simp only [← Arc.kernel_apply,Arc.raw_row,hi,ite_true,ite_self,Avg.const]

theorem action (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ)
    (h : ∀ i ∈ travel B r, f i = 0) :
    kernel (sheet μ B r) *ᵥ f = course μ B r *ᵥ f := by
  funext i
  by_cases hi : i ∈ B
  · simp only [mulVec,dotProduct,zero_row _ hi,on_marks μ B r hi,Flat.one_zero]
    simp [h _ (mem_travel.mpr hi)]
  simp only [mulVec,dotProduct,bare μ B r hi]

theorem wind_join (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    wind μ B (r++w) = wind μ B r + course μ B r *ᵥ wind μ (travel B r) w := by
  unfold wind
  rw [sheet_join,Arc.splice_drift,add_comm]
  congr 1
  exact action μ B r _ (fun _ hi => blocked μ hi _)

@[simp] theorem wind_nil (μ : Mesh L) (B : Finset (Site L)) : wind μ B [] = 0 := by
  funext i;simp [wind_eq,gain,Screen.update,disp,axial]

theorem wind_one (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    wind μ B [c] i = if i ∈ B then 0 else pulse μ B c i := by
  simp [wind_eq,pulse,Mesh.front,Screen.update,gain,disp,increment,axial]

theorem mark_step (hi : i ∈ B) (c e : Tick L) :
    increment (repl B c e) i = increment c i := by
  have hf (d : Tick L) : inc (seen B d) i = inc d i := by
    simpa only [record,disp,add_zero] using Influx.disp_record [d] hi
  rw [increment,increment,← hf (repl B c e),seen_repl,hf]

theorem pulse_tag (μ : Mesh L) (hi : i ∈ B) (c : Tick L) :
    pulse μ B c i = increment c i := by simp [pulse,mark_step hi]

theorem pulse_bound (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    |pulse μ B c i| ≤ Channel.source μ B c i :=
  (coord_unit 0).average μ B c i

theorem wind_bound (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    |wind μ B [c] i| ≤ Channel.source μ B c i := by
  rw [wind_one];split
  · rw [abs_zero];exact Channel.source_nn ..
  exact pulse_bound ..

theorem delta (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) (i : Site L) :
    wind μ B (r++w) i - wind μ B r i =
    cuts w (fun a c _ =>
      (course μ B (r++a) *ᵥ wind μ (travel B (r++a)) [c]) i) := by
  have he := Cuts.telescope w (fun a _ => wind μ B (r++a) i)
  rw [List.append_nil] at he
  rw [← he]
  apply Cuts.congr;intro a c b _
  rw [← List.append_assoc,wind_join μ B (r++a),Pi.add_apply,add_sub_cancel_left]

end Dyson.Drag
