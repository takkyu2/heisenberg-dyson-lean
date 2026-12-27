module
public import Dyson.Gas.Trace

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
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

theorem inc_cases (hL : 3 ≤ L) (a : Edge L) (i : Site L) :
    inc (some a) i = 0 ∨ inc (some a) i ∈ dirs := by
  have hh := endpoints hL a
  by_cases he : i = a.1
  · subst i;right;simpa [inc,hh] using (aim_mem a.2).1
  by_cases hf : i = tip a
  · subst i;right;simpa [inc,hh.symm] using (aim_mem a.2).2
  left;simp [inc,he,hf]

theorem sum_inc (hL : 3 ≤ L) (i : Site L) (g : Cubic.Site → ℝ) (hg : g 0 = 0) :
    ∑ a : Edge L, g (inc (some a) i) = ∑ v ∈ dirs, g v := by
  have he (a : Edge L) : g (inc (some a) i) =
      (if a.1 = i then g (aim a.2) else 0) +
      if a.1 = i - unitStep L a.2 then g (-aim a.2) else 0 := by
    have ht : a.1 = i-unitStep L a.2 ↔ i = tip a := by rw [eq_sub_iff_add_eq,eq_comm];rfl
    simp only [ht]
    by_cases h : i = a.1
    · subst i;simp [inc,endpoints hL a]
    by_cases hm : i = tip a
    · subst i;simp [inc,h,Ne.symm h]
    simp [inc,h,Ne.symm h,hm,hg]
  simp_rw [he]
  rw [Fintype.sum_prod_type,sum_comm,← sum_aim]
  apply sum_congr rfl;intro j _
  simp [sum_add_distrib]

theorem dirs_neg_sum (g : Cubic.Site → ℝ) :
    ∑ v ∈ dirs, g (-v) = ∑ v ∈ dirs, g v := by
  rw [Cubic.sum_dirs,Cubic.sum_dirs];simp only [neg_neg];ring

theorem inc_zero (hL : 3 ≤ L) (c : Tick L) (i : Site L) :
    inc c i = 0 ↔ swap c i = i := by
  constructor
  · intro he;rw [← to_dest hL,he,Bloch.reduce_zero,add_zero]
  intro he
  have hh := inc_reverse c i
  rw [he] at hh
  apply Prod.ext
  · have := congrArg Prod.fst hh;simp only [Prod.fst_zero,Prod.fst_neg] at *;omega
  apply Prod.ext
  · have := congrArg (fun p => p.2.1) hh
    simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_neg,Prod.snd_neg] at *;omega
  have := congrArg (fun p => p.2.2) hh
  simp only [Prod.snd_zero,Prod.snd_neg] at *;omega

theorem inc_joint (hL : 3 ≤ L) (a : Edge L) (h : x ≠ y) :
    inc (some a) x = 0 ∨ inc (some a) y = 0 ∨ x + reduce L (inc (some a) x) = y := by
  rw [to_dest hL,inc_zero hL,inc_zero hL,swap]
  by_cases hx : x = a.1
  · subst x
    by_cases hy : y = tip a
    · subst y;simp
    exact .inr (.inl (Equiv.swap_apply_of_ne_of_ne h.symm hy))
  by_cases hx' : x = tip a
  · subst x
    by_cases hy : y = a.1
    · subst y;simp
    exact .inr (.inl (Equiv.swap_apply_of_ne_of_ne hy h.symm))
  exact .inl (Equiv.swap_apply_of_ne_of_ne hx hx')

theorem inc_none (x : Site L) : inc none x = 0 := rfl
def double (f : Collision.Test) (x y : Site L) (v : Cubic.Site) :=
  if x+reduce L v = y then f v (-v) - f v 0 - f 0 (-v) + f 0 0 else 0

theorem Mesh.jump (μ : Mesh L) (x : Site L) (f : Cubic.Site → ℝ) :
    μ.atom (fun c => f (inc c x)) = f 0 + μ.d*∑ v ∈ dirs, (f v-f 0) := by
  rw [Mesh.expand]
  simp only [inc_none]
  exact congrArg (fun q => f 0+μ.d*q) (sum_inc μ.wide x (fun v => f v-f 0) (sub_self _))

theorem Mesh.pair (μ : Mesh L) (h : x ≠ y) (f : Collision.Test) :
    μ.atom (fun c => f (inc c x) (inc c y)) = f 0 0 + μ.d*∑ v ∈ dirs,
      (f v 0+f 0 (-v)-2*f 0 0 + double f x y v) := by
  let g := fun v => f v 0 - f 0 0
  let l := fun v => f 0 v - f 0 0
  have he (a : Edge L) :
      f (inc (some a) x) (inc (some a) y) - f 0 0 =
      g (inc (some a) x) + l (inc (some a) y) + double f x y (inc (some a) x) := by
    unfold double g l
    split
    next hx =>
      rw [to_dest μ.wide] at hx
      subst y;rw [inc_reverse];ring
    next hx =>
      rcases inc_joint μ.wide a h with hx'|hy|hy
      · rw [hx'];ring
      · rw [hy];ring
      exact False.elim (hx hy)
  rw [Mesh.expand]
  simp only [inc_none,he,sum_add_distrib]
  have hz : double f x y 0 = 0 := by simp [double,h]
  rw [sum_inc μ.wide x g (sub_self _),sum_inc μ.wide y l (sub_self _),
    sum_inc μ.wide x _ hz,← dirs_neg_sum l,← sum_add_distrib]
  congr 3
  apply sum_congr rfl;intro v _;unfold g l;ring

end Dyson.Gas
