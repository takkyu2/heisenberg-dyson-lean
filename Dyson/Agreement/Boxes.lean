module
public import Dyson.Agreement.Paths

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem spin_eq (hs : 0 ≤ s) (σ : Spin L) :
    spinLaw s σ = Core.spinLaw s 0 σ := by
  simp only [spinLaw,run_eq,norm_eq,Core.spinLaw,Core.fieldZ_zero hs,zero_mul,Real.exp_zero,mul_one]
  rfl

theorem tail_eq (hs : 0 ≤ s) (f : Site L → ℝ) (t : ℝ) :
    tail s f t = Core.MeasureSpin.tail s f t := by
  rw [tail,funext (spin_eq (L:=L) hs)]
  rfl

theorem boxes (hc : Core.Bulk s) : Concentration s := by
  obtain ⟨C,hC,N,hN,h⟩ := hc.boxes
  refine ⟨C,hC,N,hN,?_⟩
  rintro L _ R hr hl f ⟨hf,U,hp,hu,hw,hd⟩
  have he : Core.Bridge.Cells R U := by
    refine ⟨hp,hu,?_⟩
    intro D hD x hx y hy
    obtain ⟨v,hv,ht⟩ := hw D hD x hx y hy
    apply Core.Geometry.near_iff.mpr
    refine ⟨v,?_,ht⟩
    intro j
    have hg := abs_le.mp (hv j)
    simp only [Pi.zero_apply,Nat.cast_mul,Nat.cast_ofNat]
    omega
  constructor
  · intro b hb hb' hb''
    rw [tail_eq hc.warm.le]
    exact h hr hl he hf hd hb hb' hb''
  · intro ε hε hε'
    rw [tail_eq hc.warm.le]
    exact h.FM_s hN hε hε' hr hl he hf hd

end Dyson.Agreement
