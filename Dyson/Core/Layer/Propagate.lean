module
public import Dyson.Core.Layer.Serial

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}

open scoped Matrix.Norms.Operator
open NormedSpace

def stream (s : ℝ) (U : ι → A → A) : M A :=
  exp (s • ∑ i, (of (fun a b => if U i a = b then (1:ℝ) else 0)-1))

theorem day_limit (s : ℝ) (T : Bits ι → A → A) (hT : T off = id) :
    Tendsto (fun m : ℕ => transfer (s/m) T ^ m) atTop
      (𝓝 (stream s (fun e => T (lit e)))) := by
  have h0 : jumpOp T off = 1 := by ext a b;rw [Matrix.one_apply];simp [jumpOp,hT]
  have he : transfer 0 T = 1 := by
    rw [← h0]
    ext a b
    simp [transfer,integrate,blank]
  have hd : HasDerivAt (fun p => transfer p T) (∑ i, (jumpOp T (lit i)-1)) 0 := by
    simpa only [h0] using! derivative (jumpOp T)
  have hm : HasDerivAt (fun p => transfer (s*p) T) (s • ∑ i, (jumpOp T (lit i)-1)) 0 := by
    have hd' : HasDerivAt (fun p => transfer p T) (∑ i, (jumpOp T (lit i)-1)) (s*0) := by
      rwa [mul_zero]
    simpa only [Function.comp_def,mul_one] using!
      hd'.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul s)
  simpa only [div_eq_mul_inv] using! infinitesimal_product (f:=fun p => transfer (s*p) T)
    (by rwa [mul_zero]) hm

theorem tendsto_ofFn {B : Type} [Monoid B] [TopologicalSpace B] [ContinuousMul B]
    {f : Fin k → ℕ → B} {g : Fin k → B} (hf : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => (List.ofFn fun i => f i n).prod) atTop (𝓝 (List.ofFn g).prod) := by
  induction k with
  | zero => simp;exact tendsto_const_nhds
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (hf 0).mul (ih fun i => hf i.succ)

def readout (s : ℝ) (U : Fin k → ι → A → A) (V : A → ℝ) (a : A) :=
  ((List.ofFn fun i => stream (s/k) (U i)).prod *ᵥ V) a

theorem bins_limit (s : ℝ) (T : Fin k → Bits ι → A → A) (V : A → ℝ) (a : A)
    (hT : ∀ i, T i off = id) :
    Tendsto (fun m : ℕ => avg (fun _ => s/((k*m:ℕ):ℝ)) (fun x =>
        V (traceAt (fun i : Fin (k*m) => T i.divNat) x a (k*m)))) atTop
      (𝓝 (readout s (fun i e => T i (lit e)) V a)) := by
  have hh := tendsto_ofFn (fun i => day_limit (s/k) (T i) (hT i))
  have hc : Continuous (fun Q : M A => (Q *ᵥ V) a) := by
    simp only [mulVec,dotProduct]
    fun_prop
  simp_rw [bins T,Nat.cast_mul,← div_div]
  exact (hc.tendsto _).comp hh

end Dyson.Core.Layer
