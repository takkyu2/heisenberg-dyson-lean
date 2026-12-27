module
public import Dyson.Core.Layer.Batch
public import Dyson.Core.Layer.Tangent

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}

abbrev Sheet (ι : Type) (n : ℕ) := Bits (Fin n × ι)

def append (y : Bits ι) (x : Sheet ι n) : Sheet ι (n+1) :=
  uncurry (Fin.snoc (row x) y : Fin (n+1) → Bits ι)

@[simp] theorem append_first (y : Bits ι) (x : Sheet ι n) (i : Fin n) :
    row (append y x) i.castSucc = row x i := by
  funext e
  simp [row,append,uncurry]

@[simp] theorem append_last (y : Bits ι) (x : Sheet ι n) :
    row (append y x) (Fin.last n) = y := by
  funext e
  simp [row,append,uncurry]

def appendE : Bits ι × Sheet ι n ≃ Sheet ι (n+1) where
  toFun u := append u.1 u.2
  invFun z := (row z (Fin.last n),fun i => z (i.1.castSucc,i.2))
  left_inv := by
    rintro ⟨y,x⟩
    exact Prod.ext (append_last y x) (funext fun i => congrFun (append_first y x i.1) i.2)
  right_inv z := by
    funext ⟨t,e⟩
    induction t using Fin.lastCases with
    | last => exact congrFun (append_last _ _) e
    | cast i => exact congrFun (append_first _ _ i) e

theorem row_weight (q : ι → ℝ) (x : Sheet ι n) :
    Switches.prior (fun i => q i.2) x = ∏ i, Switches.prior q (row x i) :=
  Fintype.prod_prod_type _

theorem avg_append (q : ι → ℝ) (F : Sheet ι (n+1) → ℝ) :
    avg (fun i => q i.2) F =
      avg (fun i => q i.2) (fun x : Sheet ι n => avg q fun y => F (append y x)) := by
  unfold avg
  rw [← Equiv.sum_comp appendE,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change Switches.prior _ (append y x) * _ = _
  rw [row_weight,Fin.prod_univ_castSucc,row_weight q x]
  simp [mul_assoc,appendE]

def traceAt (T : Fin n → Bits ι → A → A) (x : Sheet ι n) (a : A) : ℕ → A
  | 0 => a
  | j+1 => if hj : j<n then T ⟨j,hj⟩ (row x ⟨j,hj⟩) (traceAt T x a j) else a

def jumpOp (U : Bits ι → A → A) (x : Bits ι) : M A :=
  of fun a b => if U x a = b then 1 else 0

def transfer (p : ℝ) (U : Bits ι → A → A) := integrate (jumpOp U) (fun _ => p)

theorem transfer_apply (p : ℝ) (U : Bits ι → A → A) (V : A → ℝ) (a : A) :
    (transfer p U *ᵥ V) a = avg (fun _ => p) (fun x => V (U x a)) := by
  simp only [transfer,mulVec,dotProduct,integrate,of_apply,avg,jumpOp,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul]

theorem trace_append (T : Fin (n+1) → Bits ι → A → A) (x : Sheet ι n) (y : Bits ι) (a : A)
    (j : ℕ) (hj : j ≤ n) :
    traceAt T (append y x) a j = traceAt (fun i => T i.castSucc) x a j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [traceAt,traceAt,dite_eq_left (show j<n+1 by omega),dite_eq_left (show j<n from hj),
      ih (by omega)]
    change T _ (row (append y x) (Fin.castSucc (⟨j,hj⟩ : Fin n))) _ = _
    rw [append_first];rfl

theorem trace_expected (T : Fin n → Bits ι → A → A) (p : ℝ) (V : A → ℝ) (a : A) :
    avg (fun _ => p) (fun x => V (traceAt T x a n)) =
      ((List.ofFn (fun j => transfer p (T j))).prod *ᵥ V) a := by
  induction n generalizing V with
  | zero =>
    simp only [traceAt,List.ofFn_zero,List.prod_nil,one_mulVec,avg_const]
  | succ n ih =>
    rw [avg_append (fun _ : ι => p),List.ofFn_succ',List.concat_eq_append,List.prod_append,
      List.prod_singleton,← mulVec_mulVec,← ih]
    congr 1
    funext x
    rw [transfer_apply]
    congr 1
    funext y
    rw [traceAt,dite_eq_left (show n<n+1 by omega),trace_append _ _ _ _ n le_rfl]
    rw [show (⟨n,_⟩ : Fin (n+1))=Fin.last n by rfl,append_last]

theorem bin_product {B : Type} [Monoid B] (F : Fin k → B) (m : ℕ) :
    (List.ofFn (fun i : Fin (k*m) => F i.divNat)).prod =
      (List.ofFn (fun i => F i ^ m)).prod := by
  rw [List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  have he (j : Fin m) (h) : (⟨i.val*m+j.val,h⟩ : Fin (k*m)).divNat = i := by
    apply Fin.ext
    change (i.val*m+j.val)/m = i.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt j.isLt,zero_add]
  simp [he,List.ofFn_const]

theorem bins (T : Fin k → Bits ι → A → A) (p : ℝ) (m : ℕ) (V : A → ℝ) (a : A) :
    avg (fun _ => p) (fun x => V (traceAt (fun i : Fin (k*m) => T i.divNat) x a (k*m))) =
      ((List.ofFn (fun i => transfer p (T i) ^ m)).prod *ᵥ V) a := by
  rw [trace_expected,bin_product (fun i => transfer p (T i))]

end Dyson.Core.Layer
