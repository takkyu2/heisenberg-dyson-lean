module
public import Dyson.Core.Bridge.Risk

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}


def signOf (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nonneg (P : Prop) : 0 ≤ signOf P := by unfold signOf; split <;> norm_num
theorem flag_le (P : Prop) : signOf P ≤ 1 := by unfold signOf; split <;> norm_num

def raiseAt (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (x : Site L) (j : ℕ) :=
  j = 20*d ∨ Fails B p d l u x (j-1)

def fixedPrice (d : ℕ) := (41^3 + 1) * tariff d

theorem fixed_nonneg (d : ℕ) : 0 ≤ fixedPrice d := by
  unfold fixedPrice; have := zero_le_one.trans (tariff_ge d); positivity

def fund (d j : ℕ) (τ : ℝ) (X E : ℝ) :=
  fixedPrice d * (τ*j^11*X + E/(τ*j^5))

theorem fund_nonneg (hτ : 0 ≤ τ) {X E : ℝ} (hx : 0 ≤ X) (he : 0 ≤ E) (d j : ℕ) :
    0 ≤ fund d j τ X E := mul_nonneg (fixed_nonneg d) (by positivity)

theorem fund_bound (hτ : 0 < τ) (hj : 0 < j)
    {E : Site L → ℝ} (he : ∀ i, 0 ≤ E i) (x : Site L) :
    buffer d j E x ≤ fund d j τ 1 (around (24*j) E x) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hv : vol (20*j)+1 ≤ (41^3+1)*(j:ℝ)^3 := by
    have ht := vol_scale hj 20
    norm_num at ht
    linarith [one_le_pow₀ hj' (n := 3)]
  let y := around (24*j) E x
  have hy : 0 ≤ y := around_pos he _ _
  have hh : √y ≤ τ*j^8+y/(τ*j^8) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√y-τ*j^8),Real.sq_sqrt hy,show 0 ≤ τ*j^8*√y by positivity]
  have hw := zero_le_one.trans (tariff_ge d)
  unfold buffer fund fixedPrice
  apply (mul_le_mul hv (mul_le_mul_of_nonneg_left hh hw) (by positivity) (by positivity)).trans
  apply le_of_eq
  change _ = (41^3+1)*tariff d * (τ*j^11*1 + y/(τ*j^5))
  field_simp
  <;> ring

def scalePay (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L)
    (τ : ℝ) (E : Site L → ℝ) (x : Site L) (j : ℕ) :=
  fund d j τ (signOf (raiseAt B p d l u x j)) (around (24*j) E x)

def scaleSum (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L)
    (τ : ℝ) (E : Site L → ℝ) (x : Site L) (r : ℕ) :=
  ∑ j ∈ Icc (20*d) r, scalePay B p d l u τ E x j

theorem choose_scale (hd : 20*d ≤ r) (ht : ¬Fails B p d l u x r) :
    ∃ j, j ∈ Icc (20*d) r ∧ raiseAt B p d l u x j ∧ Tower (Safe B p d l u) x j r := by
  let S := (Icc (20*d) r).filter (raiseAt B p d l u x)
  have hs : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hd⟩,.inl rfl⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image S id hs
  obtain ⟨hi,hh⟩ := mem_filter.mp hj
  refine ⟨j,hi,hh,?_⟩
  intro t hjt htr
  by_contra he
  change Fails B p d l u x t at he
  have hn : t < r := lt_of_le_of_ne htr (fun e => ht (e ▸ he))
  have hm : t+1 ≤ j := hmax (t+1) (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans (by omega),hn⟩,.inr (by simpa using he)⟩)
  omega

theorem scale_pos (hτ : 0 ≤ τ) {E : Site L → ℝ} (he : ∀ i, 0 ≤ E i)
    (B : Finset (Site L)) (l u : Strip L) (p : ℝ) (d : ℕ) (x : Site L) (r : ℕ) :
    0 ≤ scaleSum B p d l u τ E x r :=
  sum_nonneg (fun _ _ => fund_nonneg hτ (flag_nonneg _) (around_pos he _ _) _ _)

theorem Scene.stages (h : Scene B l u d k n s b p z) (hτ : 0 < τ) (hr : 20*d ≤ r)
    (he : Near x y 1) (hn : ¬Fails B p d l u x r) (f : Site L → ℝ) :
    |smooth B p d l u r f x - smooth B p d l u r f y| ≤
      scaleSum B p d l u τ (level s b (carry p B (l++u)) f) x r := by
  obtain ⟨j,hj,hs,ht⟩ := choose_scale hr hn
  obtain ⟨hi,hj'⟩ := mem_Icc.mp hj
  have := h.wide
  apply le_trans _ (single_le_sum
    (f := scalePay B p d l u τ (level s b (carry p B (l++u)) f) x)
    (fun i _ => fund_nonneg hτ.le (flag_nonneg _) (around_pos (h.positive _) _ _) _ _) hj)
  rw [scalePay,signOf,ite_eq_left hs]
  exact (h.grade (by omega) hj' ht he f).trans (fund_bound hτ (by omega) (h.positive f) _)

end Dyson.Core.Bridge
