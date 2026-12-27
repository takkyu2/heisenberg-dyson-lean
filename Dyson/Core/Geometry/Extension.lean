module
public import Dyson.Core.Geometry.Cubes
public import Dyson.Core.Geometry.Routes

/-! Control of the extension and the change of representatives from
one scale to the next. The energy density charges both endpoints. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

structure Gradient (H : Region) (f E : Point → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ E i
  edge : ∀ i j, H i → H j → step i j → (f i - f j)^2 ≤ E i

variable {x y c : Point} {r s d e : ℕ} {H : Region} {f E : Point → ℝ}

theorem Gradient.variation (h : Gradient H f E) (T : Finset Point)
    (p : Walk (fun i => i ∈ T ∧ H i) x y) :
    |f x - f y| ≤ ∑ i ∈ T, √(E i) := by
  induction T using Finset.strongInductionOn generalizing y with
  | _ T ih =>
    by_cases hxy : x = y
    · rw [hxy,sub_self,abs_zero]
      exact sum_nonneg fun _ _ => sqrt_nonneg _
    obtain ⟨v,w,hv,e,hw,he⟩ := p.initial (B := fun j => j ≠ y) hxy (by simp)
    have he' : w = y := by simpa using he
    subst w
    have ht := ih _ (erase_ssubset hw.1) (y := v)
      (hv.mono fun i hi => ⟨mem_erase.mpr ⟨hi.2,hi.1.1⟩,hi.1.2⟩)
    have hs := sqrt_le_sqrt (h.edge _ _ hw.2 hv.last.1.2 e.symm)
    rw [sqrt_sq_eq_abs,abs_sub_comm] at hs
    rw [← sum_erase_add T _ hw.1]
    exact (abs_sub_le _ _ _).trans (add_le_add ht hs)

theorem Gradient.path (h : Gradient H f E) (p : Walk (side c r H) x y) :
    (f x - f y)^2 ≤ vol r * localSum E r c := by
  have hv := h.variation (cube c r) (p.mono fun i hi => ⟨mem_cube.mpr hi.1,hi.2⟩)
  have hc := cs_sum (cube c r) (fun i => √(E i))
  simp only [card_real,sq_sqrt (h.nonneg _)] at hc
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans hc

def extend (H : Region) (d : ℕ) (f : Point → ℝ) : Point → ℝ := f ∘ rep H d

def routed (E : Point → ℝ) (d : ℕ) (x : Point) :=
  vol (10*d) * localSum E (10*d) x

theorem Gradient.scale (h : Gradient H f E) (hd : 0 < d) (he : d ≤ e) (he' : e ≤ 2*d)
    (hw : NoWall x (10*d) H d) (hv : NoWall x (3*e) H e) :
    (extend H d f x - extend H e f x)^2 ≤ routed E d x :=
  h.path (adjacent_reps hd he he' hw hv (near_self _ _))

theorem Gradient.extension (h : Gradient H f E) (hd : 0 < d)
    (hw : NoWall c (r+10*d) H d) :
    Gradient (box c r) (extend H d f) (routed E d) where
  nonneg i := mul_nonneg (vol_pos _).le (localSum_nonneg h.nonneg _ _)
  edge i j hi hj he := h.path (adjacent_reps hd le_rfl (by omega)
    (hw.restrict hi le_rfl) (hw.restrict hj (by omega)) he.short)

theorem sum_routed (h : ∀ i, 0 ≤ E i) (c : Point) (r d : ℕ) :
    localSum (routed E d) r c ≤ vol (10*d)^2 * localSum E (r+10*d) c := by
  rw [localSum]
  simp only [routed,← Finset.mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_overlap h _ _ _) (vol_pos _).le

end Dyson.Core.Geometry
