module
public import Dyson.Core.Bins.Together

@[expose] public section
noncomputable section
namespace Dyson.Core.Bins
open Finset Matrix Function Filter Topology Layer Boundary Process Switches Ledger Sweeps Refresh Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {w : ι → Edge L}

def error (s : ℝ) (k b : ℕ) := 4*(4*s*(b:ℝ))^2/k

theorem price [NeZero m] (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (w : ι → Edge L) :
    E (value (n:=k*m) h) p (fun x => dice p fun y => Ledger.one (¬Spaced k w x y)) ≤
      k*(m*Fintype.card ι:ℝ)^2 * (4*(4*p)^2) := by
  let C := Fin k × (Fin m × ι) × (Fin m × ι)
  let G (a : C) (x y : Page L (k*m)) :=
    double (fit w a.1 a.2.1) (fit w a.1 a.2.2) (both x y)
  have hw := valid L (k*m) hh hp
  apply le_trans (b:=E (value h) p (fun x => ∑ a, dice p (G a x)))
  · apply hw.mono
    intro x
    rw [← dice_sum _ (fun a => G a x)]
    apply dice_mono hp
    intro y
    apply union_one
    intro h
    obtain ⟨b,i,j,hij⟩ := not_not.mp (mt separate h)
    exact ⟨(b,i,j),mem_univ _,hij⟩
  rw [E_sum]
  apply (sum_le_sum (s:=univ) (fun (a : C) _ =>
    together hw (fit w a.1 a.2.1) (fit w a.1 a.2.2))).trans
  simp [C,sq,mul_assoc]

theorem crowded [NeZero n] (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (hk : k ∣ n) (w : ι → Edge L) :
    weigh (n:=n) p h (fun x _ => dice p fun y => Ledger.one (¬Spaced k w x y)) ≤
      error (p*n) k (Fintype.card ι) := by
  obtain ⟨m,rfl⟩ := hk
  have : NeZero m := ⟨right_ne_zero_of_mul (NeZero.ne (k*m))⟩
  simp only [weigh_eq,Labels.draw_const]
  apply (price (k:=k) (m:=m) hp hh w).trans
  unfold error
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

theorem error_zero (s : ℝ) (b : ℕ) :
    Tendsto (fun k => error s k b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))

end Dyson.Core.Bins
