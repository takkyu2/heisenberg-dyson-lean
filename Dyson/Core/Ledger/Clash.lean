module
public import Dyson.Core.Ledger.Calendar

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}
variable {δ : Type} [Fintype δ] [DecidableEq δ] [NeZero k]
variable {u : Sheet δ (k*m)} {Z : Sheet δ (k*m) → ℝ} {w : ι → δ}

def fit (w : ι → δ) (b : Fin k) (i : Fin m × ι) : Fin (k*m) × δ :=
  (finProdFinEquiv (b,i.1),w i.2)

def Clash (w : ι → δ) (u : Sheet δ (k*m)) : Prop :=
  ∃ (b : Fin k) (i j : Fin m × ι), fit w b i ≠ fit w b j ∧
    u (fit w b i) ∧ u (fit w b j)

def double (i j : ι) (x : Bits ι) := one (i ≠ j ∧ x i ∧ x j)

theorem Safe.double_bound (hw : Safe W p) (i j : ι) : E W p (double i j) ≤ (4*p)^2 := by
  unfold double
  by_cases h : i = j
  · simpa only [h,ne_eq,not_true_eq_false,false_and,one,ite_false,hw.const] using
      (sq_nonneg (4*p))
  simp only [ne_eq,h,not_false_eq_true,true_and]
  exact hw.pair h

theorem crowded (hw : Safe Z p) (w : ι → δ) :
    E Z p (fun u => one (Clash (k:=k) (m:=m) w u)) ≤
      k*(m*Fintype.card ι:ℝ)^2 * (4*p)^2 := by
  let C := Fin k × (Fin m × ι) × (Fin m × ι)
  let F (a : C) := double (fit w a.1 a.2.1) (fit w a.1 a.2.2)
  apply le_trans (b:=E Z p (fun u => ∑ a, F a u))
  · refine hw.mono fun u => union_one ?_
    rintro ⟨b,i,j,h⟩
    exact ⟨(b,i,j),mem_univ _,h⟩
  rw [E_sum]
  apply (sum_le_sum (s:=univ) (fun (a : C) _ =>
    hw.double_bound (fit w a.1 a.2.1) (fit w a.1 a.2.2))).trans
  simp [C,sq]

theorem clear (hz : ¬ Clash (k:=k) w u) (b : Fin k) (e f : Fin (k*m) × δ)
    (he : e.1.divNat = b) (hf : f.1.divNat = b) (he' : e.2 ∈ Set.range w)
    (hf' : f.2 ∈ Set.range w) (hu : u e) (hv : u f) : e = f := by
  obtain ⟨i,hi⟩ := he'
  obtain ⟨j,hj⟩ := hf'
  have ha : fit w b (e.1.modNat,i) = e := by
    rw [fit,← he,hi,← finProdFinEquiv_symm_apply,Equiv.apply_symm_apply]
  have hb : fit w b (f.1.modNat,j) = f := by
    rw [fit,← hf,hj,← finProdFinEquiv_symm_apply,Equiv.apply_symm_apply]
  exact by_contra fun h => hz ⟨b,(e.1.modNat,i),(f.1.modNat,j),by rw [ha,hb]; exact ⟨h,hu,hv⟩⟩

theorem crowded_rate [NeZero m] (hw : Safe Z (s/(↑(k*m:ℕ):ℝ))) (w : ι → δ) :
    E Z (s/(↑(k*m:ℕ):ℝ)) (fun u => one (Clash (k:=k) (m:=m) w u)) ≤
      (4*s*Fintype.card ι)^2 / k := by
  refine (crowded hw w).trans (le_of_eq ?_)
  rw [Nat.cast_mul]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  field_simp

end Dyson.Core.Ledger
