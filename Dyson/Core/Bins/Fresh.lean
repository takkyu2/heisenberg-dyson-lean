module
public import Dyson.Core.Bins.Control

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

def mass (p : ℝ) (n : ℕ) (V : Signals k ι) :=
  dice p fun y : Sheet ι n => Ledger.one (logs k y = V)

theorem mass_nn (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (V : Signals k ι) :
    0 ≤ mass p n V :=
  (dice_const _ _).symm.le.trans (dice_mono hp fun _ => one_nn _)

theorem mass_sum (p : ℝ) (n : ℕ) :
    ∑ V : Signals k ι, mass p n V = 1 := by
  unfold mass
  rw [← dice_sum p (fun V (y : Sheet ι n) => Ledger.one (logs k y = V))]
  refine Eq.trans ?_ (dice_const (ι:=Fin n × ι) p 1)
  congr 1;funext y
  rw [Fintype.sum_eq_single (logs k y)]
  · simp [Ledger.one]
  intro i hi; exact ite_eq_right (Ne.symm hi)

theorem dice_scope (p : ℝ) (n : ℕ) (hw : Injective w) (f : Signals k ι → ℝ) :
    dice p (fun y : Page L n => f (heard k w y)) = ∑ V, mass p n V * f V := by
  let b := enlarge (⟨w,hw⟩ : ι ↪ Edge L)
  have he (x : Sheet ι n) (y : Sheet (Outer (⟨w,hw⟩ : ι ↪ Edge L)) n) :
      heard k w (Boundary.both b (x,y)) = logs k x := by
    ext ⟨i,j⟩
    rw [hear]
    change (∃ l, bin k l=i ∧ Boundary.both b (x,y) (l,b (.inl j))) ↔ _
    simp only [both_left,logs,pending,mem_filter,mem_univ,true_and,Fin.isLt]
  rw [dice_eq,both_avg b p (fun x => f (logs k x)) (fun _ => 1) _ (fun x y => by rw [he,mul_one]),
    avg_const,mul_one]
  simp only [mass,← dice_mul]
  rw [← dice_sum p (fun V (y : Sheet ι n) => Ledger.one (logs k y = V)*f V)]
  simp [Ledger.one,dice_eq]

def chance (s : ℝ) (V : Signals k ι) :=
  poisson s (fun _ : ι => (1:Equiv.Perm Unit)) (fun u : Memory Unit ι k => Ledger.one (u.2 = V))

theorem chance_limit (s : ℝ) (V : Signals k ι) :
    Tendsto (fun n : ℕ => mass (s/((k*n:ℕ):ℝ)) (k*n) V) atTop (𝓝 (chance s V)) := by
  have hd : Day (fun _ : Bits ι => (1:Equiv.Perm Unit)) (fun _ => 1) := ⟨rfl,fun _ => rfl⟩
  simpa only [mass,dice_eq,logs_mul,chance] using
    (poisson_limit hd s (fun u : Memory Unit ι k => Ledger.one (u.2 = V)))

theorem chance_arbitrary {l : Filter I} (s : ℝ) (V : Signals k ι) {b : I → ℕ}
    (hb : Tendsto b l atTop) (hk : ∀ᶠ i in l, k ∣ b i) :
    Tendsto (fun i => mass (s/(b i:ℝ)) (b i) V) l (𝓝 (chance s V)) := by
  have ht : Tendsto (fun i => (b i)/k) l atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hb.eventually (eventually_ge_atTop (n*k))] with i hi
    exact (Nat.le_div_iff_mul_le (NeZero.pos _)).mpr hi
  refine ((chance_limit s V).comp ht).congr' ?_
  filter_upwards [hk] with i hi
  simp only [Function.comp_apply,Nat.mul_div_cancel' hi]

end Dyson.Core.Bins
