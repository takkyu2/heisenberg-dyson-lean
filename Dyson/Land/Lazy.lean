module
public import Dyson.Visit.Time
public import Dyson.Flood.Back
public import Dyson.Flood.Rate
public import Dyson.Core.Bridge.Clear
public import Dyson.Core.Pass.Nash

@[expose] public section
noncomputable section
namespace Dyson.Land
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}

theorem variance (hs : Rotation.Slow μ) (F : Tick L → ℝ) :
    μ.d * ∑ a : Edge L, (F none - F (some a))^2 ≤
    3*(μ.atom (fun c => F c ^ 2) - μ.atom F ^ 2) := by
  have ht (x : ℝ) : μ.atom (fun c => (x-F c)^2) =
      x^2-2*x*μ.atom F+μ.atom (fun c => F c^2) := by
    simp only [sub_sq,Avg.add,Avg.sub,Avg.const,Avg.scale]
  have he := ht (F none)
  rw [μ.expand] at he
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_add] at he
  have hn : (1:ℝ)/2 * (μ.atom F - F none)^2 ≤ μ.atom (fun c => (μ.atom F - F c)^2) := by
    change _ ≤ μ.pull (fun c => (μ.atom F-F c)^2)
    rw [Mesh.pull]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (by unfold Rotation.Slow at hs;linarith only [hs]) (sq_nonneg _))
      (mul_nonneg μ.nn (sum_nonneg fun _ _ => sq_nonneg _))
  rw [ht] at hn
  linarith only [he,hn]

theorem flow (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    Pass.Flow B (travel B r) (course μ B r) := by
  refine ⟨course_sub ..,by rw [← backwards];exact course_sub ..,?_⟩
  intro i j he
  constructor
  · intro hi
    rw [on_marks μ B r hi j] at he
    by_cases hh : dest r i = j
    · rw [← hh]; exact mem_travel.mpr hi
    exact (he (by simp [Ledger.one,hh])).elim
  intro hj
  by_contra hi
  exact he (exits μ r hi hj)

theorem one_course (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    course μ B [c] = gate μ B c := by rw [front,Flood.empty,mul_one]

theorem gate_act (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (f : Site L → ℝ) (i : Site L) :
    (gate μ B c *ᵥ f) i = μ.atom (fun e => f (swap (repl B c e) i)) :=
  gate_eval μ B c i f

theorem dissipation (hs : Rotation.Slow μ) (hc : seen B c = none) (f : Site L → ℝ) :
    μ.d * dirichlet B f ≤ 3*(norm2 f - norm2 (gate μ B c *ᵥ f)) := by
  have ht (i : Site L) := variance hs (fun e => f (swap (repl B c e) i))
  simp only [repl,hc,ite_true,show spare B none = none from rfl,show swap (none : Tick L) = 1 from rfl,
    Equiv.Perm.one_apply] at ht
  have hh := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,← Avg.sum,sum_comm] at hh
  have he (e : Tick L) : ∑ i, f (swap (spare B e) i)^2 = ∑ i, f i^2 :=
    Equiv.sum_comp _ (fun i => f i^2)
  simp only [he,Avg.const] at hh
  rw [norm2_eq,norm2_eq,l2_sq,l2_sq]
  simp only [gate_act,repl,hc,ite_true]
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ μ.nn
  apply sum_le_sum;intro a _
  by_cases h : Free B a
  · rw [edgeEnergy,ite_eq_left (show a.1 ∉ B ∧ tip a ∉ B from h)]
    apply le_trans _ (single_le_sum (s:=univ) (f:=fun i => (f i-f (swap (spare B (some a)) i))^2)
      (fun _ _ => sq_nonneg _) (mem_univ a.1))
    simp [spare,h,Gas.swap]
  rw [edgeEnergy,ite_eq_right (show ¬(a.1 ∉ B ∧ tip a ∉ B) from h)]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Dyson.Land
