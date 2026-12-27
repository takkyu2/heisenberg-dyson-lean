module
public import Dyson.Collision.Convolution
public import Dyson.Core.Pointed.Average
public import Dyson.Bloch.Volume

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}

abbrev Tick (L : ℕ) := Option (Edge L)
abbrev Story (L : ℕ) := List (Tick L)

structure Mesh (L : ℕ) [NeZero L] where
  d : ℝ
  hd : 0 < d
  one : Fintype.card (Edge L) * d ≤ 1
  hs : 24*d ≤ 1
  wide : 3 ≤ L

namespace Mesh
variable (μ : Mesh L)

theorem nn : 0 ≤ μ.d := μ.hd.le
theorem dt : μ.d ≤ 1 := by linarith only [μ.hs]

def pull (f : Tick L → ℝ) :=
  (1 - Fintype.card (Edge L)*μ.d) * f none + μ.d * ∑ a : Edge L, f (some a)

def atom : Avg (Tick L) where
  op := {
    toFun := μ.pull
    map_add' := fun f g => by simp only [pull,Pi.add_apply,sum_add_distrib];ring
    map_smul' := fun c f => by
      simp only [pull,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← Finset.mul_sum];ring }
  increasing h := add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr μ.one))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) μ.nn)
  normalized c := by
    change μ.pull (fun _ => c) = c
    rw [pull,sum_const,card_univ,nsmul_eq_mul];ring

theorem expand (f : Tick L → ℝ) :
    μ.atom f = f none + μ.d * ∑ a : Edge L, (f (some a)-f none) := by
  change μ.pull f = _
  rw [pull,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul];ring

theorem swap (ν : Avg α) (F : Tick L → α → ℝ) :
    μ.atom (fun x => ν (F x)) = ν (fun a => μ.atom (fun x => F x a)) := by
  simp only [expand,Avg.add,Avg.scale,Avg.sum,Avg.sub]

def run : ℕ → Avg (Story L)
  | 0 => {
    op := LinearMap.proj []
    increasing := fun h => h []
    normalized := fun _ => rfl }
  | n+1 => {
    op := {
      toFun := fun F => μ.atom fun x => run n fun r => F (x::r)
      map_add' := fun F G => by simp only [Pi.add_apply,Avg.add]
      map_smul' := fun c F => by
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Avg.scale] }
    increasing := fun h => μ.atom.mono fun _ => (run n).mono fun _ => h _
    normalized := fun c => by
      change μ.atom (fun _ => run n fun _ => c) = c
      simp only [Avg.const] }

@[simp] theorem run_zero (F : Story L → ℝ) : μ.run 0 F = F [] := by rw [run];rfl

theorem front (n : ℕ) (F : Story L → ℝ) :
    μ.run (n+1) F = μ.atom fun x => μ.run n fun r => F (x::r) := by rw [run];rfl

theorem commute (n : ℕ) (ν : Avg α) (F : Story L → α → ℝ) :
    μ.run n (fun r => ν (F r)) = ν (fun a => μ.run n (fun r => F r a)) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [front]
    simp_rw [fun x => ih (fun r => F (x::r))]
    rw [swap]
    simp_rw [front]

theorem join (m n : ℕ) (F : Story L → ℝ) :
    μ.run (m+n) F = μ.run m fun r => μ.run n fun u => F (r++u) := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,front,front]
    simp_rw [fun x => ih (fun r => F (x::r))];rfl

theorem back (n : ℕ) (F : Story L → ℝ) :
    μ.run (n+1) F = μ.run n fun r => μ.atom fun x => F (r++[x]) := by
  rw [join]
  simp only [front,run_zero]

theorem reverse (n : ℕ) (F : Story L → ℝ) :
    μ.run n (fun r => F r.reverse) = μ.run n F := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [front,back,commute]
    simp only [List.reverse_cons]
    exact congrArg μ.atom.op (funext fun x => ih (fun r => F (r++[x])))

theorem compare (n : ℕ) {F G : Story L → ℝ}
    (h : ∀ r : Story L, r.length = n → F r ≤ G r) : μ.run n F ≤ μ.run n G := by
  induction n generalizing F G with
  | zero => simpa using h [] rfl
  | succ n ih =>
    rw [front,front]
    exact μ.atom.mono fun x => ih fun r hr => h (x::r) (by simp [hr])

end Mesh

end Dyson.Gas
