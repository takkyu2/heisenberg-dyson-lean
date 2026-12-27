module
public import Dyson.Core.Shelves.Space

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}

def Regular (m k : ℕ) (s z p : ℝ) (L n : ℕ) [NeZero L] :=
  size L*(4*p) ≤ delay L ∧ ∀ hp : p ∈ Set.Icc (0:ℝ) 1,
    Spacious L m → z ∈ Set.Icc (0:ℝ) (edgeOf L m) → k ∣ n →
    ∃ T W : Rows L hp n, Order L m (n/k) n s z hp T W

theorem stage_regular (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    {I : Type} (l : Filter I) (j : I → ℕ) (t : I → ℝ) :
    ∀ᶠ M in stage hs l j t, Regular m k s M.z M.p M.L M.n := by
  rw [stage,eventually_map,eventually_curry_iff]
  apply Eventually.of_forall
  intro i
  have hd : 0 < delay (side (j i)) := by
    unfold delay;have := NeZero.pos (side (j i));positivity
  have he : Tendsto (fun U => size (side (j i))*(4*dt s m U)) atTop (𝓝 0) := by
    simpa using ((dt_zero s m).const_mul 4).const_mul (size (side (j i)))
  filter_upwards [grid_at hs (t i) (j i),(refine_top (j i)).eventually
    (mesh_eventually (side (j i)) s m),(refine_top (j i)).eventually
    (he.eventually_le_const hd)] with u hu hm hh
  rw [hu,show (grid hs (t i) (j i) u).n = rows (j i) m u from rfl,rewrite_rows]
  exact ⟨hh,fun hp hl hz hk => design hs hc hl hm hp hw hk hz⟩

structure Booked (s : ℝ) (m k : ℕ) (M : Model) : Prop where
  time : M.temp = s
  broad : 100*rangeAt (blockSize m) (index M.L) < M.L
  top : 1 ≤ (1-M.z)*M.V
  short : size M.L*(4*M.p) ≤ delay M.L
  witness : ∃ T W : Rows M.L M.hp M.n, Order M.L m (M.n/k) M.n s M.z M.hp T W

theorem booked (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : ∀ᶠ M in together hs, Booked s m k M := by
  have h : ColdLimit s (together hs) := Pointed.joint hs H
  have hR : ∀ᶠ M in together hs, Regular m k s M.z M.p M.L M.n := eventually_sup.mpr
    ⟨stage_regular hs hc hw _ _ _,stage_regular hs hc hw _ _ _⟩
  have : NeZero k := ⟨hw.pos.ne'⟩
  filter_upwards [h.time,h.toFine.side.eventually (length_small (blockSize m)),
    (cold_mass h).eventually (eventually_ge_atTop 1),hR,h.toFine.side.eventually hc.1.large,
    cold_edge h m,h.toFine.bin k] with M ht hl hg hr hv hz hk
  exact ⟨ht,hl,hg,hr.1,hr.2 M.hp (hv inferInstance) hz (hk.trans M.fine)⟩

end Dyson.Core.Shelves
