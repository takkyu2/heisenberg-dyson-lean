module
public import Dyson.Core.Geometry.Rectangle

/-! A discrete Poincaré lemma on a box. A closed edge function is
integrated along simultaneous coordinate clamps. -/

@[expose] public section
namespace Dyson.Core.Geometry
open Finset

abbrev Cochain := Point → Point → ℤ

def LocalExact (c : Point) (r : ℕ) (f : Cochain) :=
  ∀ x, near c x r → ∃ u : Point → ℤ,
    ∀ y z, near c y r → near c z r → near x y 1 → near x z 1 →
      f y z = u z - u y

def clamp (c : Point) (r n : ℕ) (x : Point) : Point :=
  fun i => min (x i) (c i - r + n)

variable {c x y : Point} {r : ℕ} {f : Cochain}

theorem clamp_inside (n : ℕ) (h : near c x r) : near c (clamp c r n x) r := by
  intro i
  have := h i; simp only [clamp]; omega

theorem clamp_short {m n : ℕ} (h : near x y 1) (hm : m ≤ n+1) (hn : n ≤ m+1) :
    near (clamp c r m x) (clamp c r n y) 1 := by
  intro i; have := h i; simp only [clamp]; omega

theorem clamp_zero (h : near c x r) : clamp c r 0 x = fun i => c i - r := by
  funext i; have := h i; simp only [clamp]; omega

theorem clamp_end (h : near c x r) : clamp c r (2*r) x = x := by
  funext i; have := h i; simp only [clamp]; omega

def integrate (c : Point) (r : ℕ) (f : Cochain) (n : ℕ) (x : Point) :=
  ∑ k ∈ range n, f (clamp c r k x) (clamp c r (k+1) x)

theorem LocalExact.primitive (h : LocalExact c r f) (hx : near c x r) (hy : near c y r)
    (he : step x y) (n : ℕ) :
    f (clamp c r n x) (clamp c r n y) =
      integrate c r f n y - integrate c r f n x := by
  induction n with
  | zero =>
    obtain ⟨u,hu⟩ := h _ (clamp_inside 0 hx)
    have hz := hu _ _ (clamp_inside 0 hx) (clamp_inside 0 hy)
      (near_self _ _) (clamp_short he.short (by omega) (by omega))
    rw [clamp_zero hx,clamp_zero hy] at hz ⊢
    simpa [integrate] using hz
  | succ n ih =>
    obtain ⟨u,hu⟩ := h _ (clamp_inside n hx)
    have h1 : near (clamp c r n x) (clamp c r n y) 1 :=
      clamp_short he.short (by omega) (by omega)
    have h2 : near (clamp c r n x) (clamp c r (n+1) x) 1 :=
      clamp_short (near_self _ _) (by omega) (by omega)
    have h3 : near (clamp c r n x) (clamp c r (n+1) y) 1 :=
      clamp_short he.short (by omega) (by omega)
    have h4 := hu _ _ (clamp_inside n hx) (clamp_inside n hy) (near_self _ _) h1
    have h5 := hu _ _ (clamp_inside n hx) (clamp_inside (n+1) hx) (near_self _ _) h2
    have h6 := hu _ _ (clamp_inside n hy) (clamp_inside (n+1) hy) h1 h3
    have h7 := hu _ _ (clamp_inside (n+1) hx) (clamp_inside (n+1) hy) h2 h3
    rw [integrate,integrate,sum_range_succ,sum_range_succ]
    unfold integrate at ih
    linarith

theorem LocalExact.potential (h : LocalExact c r f) :
    ∃ u : Point → ℤ, ∀ x y, near c x r → near c y r → step x y → f x y = u y - u x := by
  refine ⟨integrate c r f (2*r),fun x y hx hy he => ?_⟩
  simpa only [clamp_end hx,clamp_end hy] using h.primitive hx hy he (2*r)

end Dyson.Core.Geometry
