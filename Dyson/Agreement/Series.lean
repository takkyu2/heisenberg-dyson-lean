module
public import Dyson.Agreement.Winding
public import Dyson.Stiff.Physical

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem n_eq (s : ℝ) : n s = Thermal.returnSum s 1 := by
  simp only [Thermal.returnSum,one_pow,one_mul]
  rfl

theorem bond_eq (s : ℝ) : bond s = Thermal.bondSum s 1 := by
  simp only [Thermal.bondSum,one_pow,one_mul]
  rfl

theorem bloch : Heisenberg.Bloch := by
  obtain ⟨C,hC,h⟩ := Dyson.Bloch.magnetization
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with s ht hs
  rw [n_eq]
  exact ⟨(Thermal.return_expansion hs).1,(Thermal.bond_expansion hs).1,ht.2⟩

theorem dyson : DysonSeries := by
  filter_upwards [Stiff.M1,Stiff.M10,Stiff.coefficient,Stiff.winding_positive]
    with s ha hb hc hw β t hβ _ he
  obtain ⟨hk,hp⟩ := hw β t hβ he
  rw [K_eq hk,n_eq,bond_eq]
  exact ⟨hp,(ha β t he).1,(ha β t he).2,hb β t he,hc β t he⟩

theorem two_tags : TwoTags := by
  refine ⟨Cubic.integrable_invD,Cubic.x_unit.1,Cubic.x_unit.2,
    fun _ _ hn _ ht => Cubic.axialProbability_bounds hn ht,?_,Cubic.Q_twoTag,
    Cubic.Q_interval.1,Cubic.Q_interval.2,Thermal.scattering_negative,Thermal.spin_interval⟩
  apply Integrable.of_integral_ne_zero
  change Cubic.Gstar ≠ 0
  linarith only [Cubic.twoTag_interval.1]

end Dyson.Agreement
