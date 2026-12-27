module
public import Dyson.Screen.Steps

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

/-- A finite-volume bound. The constant may depend on the box and the field. -/
def Modest (t : α → ℝ) (f : α → ℝ) := ∃ k : ℝ, 0 ≤ k ∧ ∀ a, |f a| ≤ exp (k*(1+|t a|))

variable {ι κ γ : Type} {f g : α → ℝ} {T : α → ℝ}

namespace Modest

theorem of_bound {c : ℝ} (h : ∀ a, |f a| ≤ c) : Modest T f := by
  refine ⟨|c|,abs_nonneg _,fun a => (h a).trans ?_⟩
  apply le_trans _ (add_one_le_exp _)
  nlinarith [le_abs_self c,mul_nonneg (abs_nonneg c) (abs_nonneg (T a))]

theorem const (c : ℝ) : Modest T (fun _ => c) := of_bound (c:=|c|) (fun _ => le_rfl)
theorem finite [Finite ι] (v : ι → ℝ) (w : α → ι) :
    Modest T (fun a => v (w a)) := by
  let := Fintype.ofFinite ι
  apply of_bound (c:=∑ i, |v i|)
  exact fun a => single_le_sum (f:=fun i => |v i|) (fun _ _ => abs_nonneg _) (mem_univ (w a))

theorem id : Modest T T := by
  refine ⟨1,zero_le_one,fun a => le_trans ?_ (add_one_le_exp _)⟩
  linarith

theorem mono (hg : Modest T g) (h : ∀ a, |f a| ≤ |g a|) : Modest T f := by
  obtain ⟨k,hk,he⟩ := hg;exact ⟨k,hk,fun a => (h a).trans (he a)⟩

theorem mul (hf : Modest T f) (hg : Modest T g) : Modest T (fun a => f a * g a) := by
  obtain ⟨k,hk,hf⟩ := hf;obtain ⟨l,hl,hg⟩ := hg
  refine ⟨k+l,add_nonneg hk hl,fun a => ?_⟩
  rw [abs_mul,add_mul,exp_add]
  exact mul_le_mul (hf a) (hg a) (abs_nonneg _) (exp_pos _).le

theorem add (hf : Modest T f) (hg : Modest T g) : Modest T (fun a => f a + g a) := by
  obtain ⟨k,hk,hf⟩ := hf;obtain ⟨l,hl,hg⟩ := hg
  refine ⟨1+(k+l),by positivity,fun a => (abs_add_le ..).trans ?_⟩
  rw [add_mul,one_mul,exp_add]
  have hu : 0 ≤ 1+|T a| := by positivity
  have hb : (2:ℝ) ≤ exp (1+|T a|) :=
    le_trans (by linarith [abs_nonneg (T a)]) (add_one_le_exp _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  rw [two_mul]
  exact add_le_add ((hf a).trans (exp_le_exp.mpr (by gcongr;linarith)))
    ((hg a).trans (exp_le_exp.mpr (by gcongr;linarith)))

theorem sub (hf : Modest T f) (hg : Modest T g) : Modest T (fun a => f a - g a) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem sum (s : Finset ι) (F : ι → α → ℝ) (h : ∀ i, Modest T (F i)) :
    Modest T (fun a => ∑ i ∈ s, F i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (T:=T) 0)
  | @insert x s hx ih => simpa only [sum_insert hx] using (h x).add ih

theorem prod (s : Finset ι) (F : ι → α → ℝ) (h : ∀ i, Modest T (F i)) :
    Modest T (fun a => ∏ i ∈ s, F i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (T:=T) 1)
  | @insert x s hx ih => simpa only [prod_insert hx] using (h x).mul ih

theorem ite (p : α → Prop) [DecidablePred p] (hf : Modest T f) (hg : Modest T g) :
    Modest T (fun a => if p a then f a else g a) := by
  have hh : Modest T (fun a => |f a|) := hf.mono (fun a => (abs_abs _).le)
  have hi : Modest T (fun a => |g a|) := hg.mono (fun a => (abs_abs _).le)
  apply (hh.add hi).mono
  intro a
  split <;> exact le_trans (by first | exact le_add_of_nonneg_right (abs_nonneg _) |
    exact le_add_of_nonneg_left (abs_nonneg _)) (le_abs_self _)

theorem det [Fintype ι] [DecidableEq ι] (A : α → M ι) (h : ∀ i j, Modest T (fun a => A a i j)) :
    Modest T (fun a => (A a).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  exact (const _).mul (prod _ _ fun _ => h _ _)

theorem spliceAt [Fintype ι] [DecidableEq ι] (A D : α → Aug ι)
    (ha : ∀ i j, Modest T (fun a => A a i j)) (hd : ∀ i j, Modest T (fun a => D a i j))
    (i j : Ext ι) : Modest T (fun a => splice (A a) (D a) i j) := by
  simp only [splice_entry];split_ifs <;>
    exact ((sum _ _ (fun _ => (ha _ _).mul (hd _ _))).add (by first | apply ha | apply const)).add
      (by first | apply hd | apply const)

theorem test [Fintype ι] [DecidableEq ι] {F : Aug ι → ℝ} (h : Test F) (A : α → Aug ι)
    (ha : ∀ i j, Modest T (fun a => A a i j)) : Modest T (fun a => F (A a)) := by
  obtain ⟨κ,hκ,dκ,c,D,P,Q,he⟩ := h
  simp only [he]
  apply (const _).mul
  apply det
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply]
  exact (const _).add (sum _ _ fun _ =>
    (sum _ _ fun _ => (const _).mul (ha _ _)).mul (const _))

end Modest

end Dyson.Screen
