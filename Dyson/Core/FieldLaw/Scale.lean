module
public import Dyson.Core.FieldLaw.Common

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}
open Dyson.Core.Geometry
variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]

theorem normalize (G : α → ℝ) : ∃ c > 0, ∃ F : α → ℝ, (∀ u, |F u| ≤ 1) ∧ G = fun u => c*F u := by
  let C := 1+∑ x, |G x|
  have hp : 0 < C := by unfold C;positivity
  refine ⟨C,hp,fun u => G u/C,?_,?_⟩
  · intro u
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact (single_le_sum (f:=fun x => |G x|) (fun _ _ => abs_nonneg _) (mem_univ u)).trans
      (le_add_of_nonneg_left zero_le_one)
  funext u;exact (mul_div_cancel₀ _ hp.ne').symm

theorem site_scale (L : ℕ) [NeZero L] (s h c : ℝ) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) :
    expectationAt L s h w (fun u => c*G u) = c * expectationAt L s h w G :=
  E_scale s h c (sight w G (0:Site L))

theorem Ordered.scale (H : Ordered s) (w : ι → Point × Fin 3) (c : ℝ) (hG : ∀ u, |G u| ≤ 1) :
    infinite s w (fun u => c*G u) = c * infinite s w G := by
  have he := (H.C2 w hG).const_mul c
  simp_rw [← site_scale] at he
  exact he.limUnder_eq

theorem Ordered.all (H : Ordered s) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ)
    {I : Type} {l : Filter I} {j : I → ℕ} {f : I → ℝ}
    (hj : Tendsto j l atTop) (hp : ∀ᶠ i in l, 0 ≤ f i) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => expectationAt (side (j i)) s (f i) w G) l (𝓝 (infinite s w G)) := by
  obtain ⟨c,_,F,hF,rfl⟩ := normalize G
  simp_rw [H.scale w c hF,site_scale]
  exact (H.C7 w hF hj hp hf).const_mul _

theorem Ordered.zero (H : Ordered s) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) :
    Tendsto (fun n => expectationAt (side n) s 0 w G) atTop (𝓝 (infinite s w G)) :=
  H.all w G tendsto_id (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds

theorem Ordered.range (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1) :
    |infinite s w G| ≤ 1 :=
  le_of_tendsto (H.C2 w hG).abs (Eventually.of_forall fun _ =>
    observe_abs H.warm.le 0 (fun _ => hG _))

end Dyson.Core.FieldLaw
