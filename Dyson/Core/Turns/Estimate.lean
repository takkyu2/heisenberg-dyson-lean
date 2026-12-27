module
public import Dyson.Core.Turns.Pay

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {A : Curve α} {s : Frame α L} {S : Finset α} {m : ℕ} {d : ℝ}

def out (L V m : ℕ) (a t : ℝ) :=
  residue L t * (2*(V * (2/a))) + (m^2:ℕ)*(residue L t * (2*(exp 1*V)))

theorem control (h : Regular A K X Y) (hh : Drain K z) (ht : Drain Kᵀ z)
    (he : Expense K X Y f) (hf : ∀ i, 0 ≤ f i) (hw : Bound s K X Y H D)
    (hr : 0 < s.rate) (hp : Control S H a b) (hm : Control S D a b)
    (hl : 4*b*((m^2:ℕ):ℝ) ≤ 1) (hk : Decay (R S K) m c d v) :
    let V := Fintype.card α
    let e := out L V m a s.rate
    let M := ∑ i, f i
    |Flight.first K X| ≤ e + 3*forecast c d v m * sqrt (2*V*M) ∧
    |second K X Y| ≤ e + 6*variance c d v m * M := by
  intro V e M
  have hJ := hh.kill S
  have hR := hh.renew S
  have kJ := reg_T h S
  have kR := reg_R h hJ.unit
  have hb := hw.renew hp hm hJ.tiny hJ.unit
  have hx := renew_ticket hh ht he hw hp hm
  have hq := hh.sum_fee ht hf S
  obtain ⟨hy,hz⟩ := split_log h hh.unit hJ.unit hR.unit

  have combine {u x y k p w : ℝ} (h₁ : |u| ≤ k) (h₂ : |x-y| ≤ p)
      (h₃ : |y| ≤ w) : |u+x| ≤ k+w+p := by
    linarith [abs_add_le u x,abs_sub_abs_le_abs_sub x y]
  rw [hy,hz]
  unfold e out M V
  have := hk.ha; have := hk.hb; have := hk.hv
  constructor
  · apply combine (hw.entire hr hp hm hJ.tiny hJ.unit
      (fun n => ((hw.kill S).item hr n).1) (sum_first _ hJ.tiny hJ.unit)) _
      (hw.finite hr hp hm hJ.tiny hJ.unit (fun n => (hb.item hr n).1) hl)
    apply (hx.long₁ kR hR.tiny hR.unit hk).trans
    unfold forecast
    gcongr
  apply combine (hw.entire hr hp hm hJ.tiny hJ.unit
    (fun n => ((hw.kill S).item hr n).2) (kJ.sum_second hJ.tiny hJ.unit)) _
    (hw.finite hr hp hm hJ.tiny hJ.unit (fun n => (hb.item hr n).2) hl)
  apply (hx.long₂ kR hR.tiny hR.unit hk).trans
  unfold variance
  gcongr

end Dyson.Core.Turns
