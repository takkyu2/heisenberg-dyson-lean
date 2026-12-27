module
public import Dyson.Core.Exception.Scale
public import Dyson.Core.Exception.Mesh

@[expose] public section
noncomputable section
namespace Dyson.Core.Exception
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Revelation Dilute
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {a : Lift α} {B D : Finset α} {i j : α} {z w p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]
open Dyson.Core.Pointed Refresh FieldLaw
variable {M : Model} {u j : ℕ} {hs : Bracket s u} {φ : Filter Model}
variable {I : Type} {l : Filter I} {b : I → ℕ} {t : I → ℝ}
  {ε : ℝ}

set_option maxHeartbeats 600000 in
theorem fade (hs : Bracket s u) (hc : Cold u) (H : Ordered s) (D : Drive l b t) :
    Tendsto (fun M => shrink M u) (stage hs l b t) (𝓝 0) := by
  obtain ⟨c,ht⟩ := rate_bound hs hc H
  rw [stage,tendsto_map'_iff]
  apply (double (a:=fun i => exp (-(t i/2)*(4*smallRate u*(side (b i):ℝ)^3)) *
        pinZ (side (b i)) s (t i/2) ∅ / pinZ (side (b i)) s (t i) ∅) (g:=fun i => shrink (grid hs (t i.1) (b i.1) i.2) u)
    (D.pos.mono fun i hi => shrink_limit hs (b i) hi)).mpr
  have hx : Tendsto (fun i => exp (c-smallRate u*(t i*(side (b i):ℝ)^3))) l (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp (f:=fun i => c-smallRate u*(t i*(side (b i):ℝ)^3))
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [(D.mass.const_mul_atTop (smallRate_pos u)).eventually
      (eventually_ge_atTop (c-y))] with i hi
    exact sub_le_comm.mp hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
  · exact Eventually.of_forall fun i => div_nonneg
      (mul_pos (exp_pos _) (Layer.pin_pos hs.pos.le _)).le (Layer.pin_pos hs.pos.le _).le
  filter_upwards [D.pos,D.large.eventually ht] with i hi hh
  exact hh _ hi

theorem dim (hs : Bracket s u) (hm : 0 < m s) (D : Drive l b t) :
    ∀ᶠ M in stage hs l b t, halfGain M ≤ 12*s+1 := by
  rw [stage,eventually_map,eventually_curry_iff]
  filter_upwards [D.pos] with i hi
  exact (half_limit hs (b i) hi).eventually_le_const
    ((Polar.Ry_bound _ hs.pos.le hm (mul_pos (half_pos hi) (volume_pos (side (b i))))).trans_lt
      (lt_add_one _))

theorem K4 (hs : Bracket s u) (hc : Cold u) (H : Ordered s) (hε : 0 < ε) :
    ∀ᶠ M in together hs, weigh M.p M.h (fun _ : M.Tape => rare M u) ≤ ε ∧
      Pointed.total M (fun x B => rare M u B * gain M.z (panel M.p x B)) ≤ ε := by
  have ht : Tendsto (fun M => shrink M u) (together hs) (𝓝 0) :=
    tendsto_sup.mpr ⟨fade hs hc H wide,fade hs hc H thin⟩
  have hb : ∀ᶠ M in together hs, halfGain M ≤ 12*s+1 :=
    eventually_sup.mpr ⟨dim hs H.ferro wide,dim hs H.ferro thin⟩
  have h₁ := ht.const_mul 2
  have h₂ := (ht.const_mul 32).mul_const (12*s+1)
  rw [mul_zero] at h₁
  rw [mul_zero,zero_mul] at h₂
  filter_upwards [hb,h₁.eventually_le_const hε,h₂.eventually_le_const hε] with M hm h₁ h₂
  have hp : 0 ≤ shrink M u := div_nonneg (mul_pos (exp_pos _)
    (normAt_pos M (half_pos M.field))).le (normAt_pos M M.field).le
  exact ⟨(probability M u).trans h₁,(rare_cost M u).trans ((mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) hp)).trans h₂)⟩

end Dyson.Core.Exception
