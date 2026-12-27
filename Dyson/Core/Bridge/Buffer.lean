module
public import Dyson.Core.Bridge.Enclose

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


def smooth (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (r : ℕ)
    (f : Site L → ℝ) (x : Site L) := f (center B (anchor (Safe B p d l u) r x))

def buffer (d r : ℕ) (E : Site L → ℝ) (x : Site L) :=
  (vol (20*r)+1) * (tariff d * √(around (24*r) E x))

omit [NeZero L] in
theorem buffer_pos (d r : ℕ) (E : Site L → ℝ) (x : Site L) :
    0 ≤ buffer d r E x :=
  mul_nonneg (add_nonneg (vol_pos _).le zero_le_one)
    (mul_nonneg (zero_le_one.trans (tariff_ge _)) (sqrt_nonneg _))

theorem Scene.through (h : Scene B l u d k n s b p z) (hr : d ≤ r)
    (hw : Walk (Geometry.side (Geometry.point x) (20*r) (SafeSet B p d l u)) v w)
    (f : Site L → ℝ) :
    |f (center B (proj L v)) - f (center B (proj L w))| ≤ vol (20*r) *
      (tariff d * √(around (24*r) (level s b (carry p B (l++u)) f) x)) := by
  have ht := zero_le_one.trans (tariff_ge d)
  refine path_bound (f := fun i => f (center B (proj L i))) hw (by positivity) ?_
  intro i j hi hj hs ht' he
  refine (h.compare hs ht' (project_near L he.short) f).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (around_mono (a := 20*r) (h.positive _) ?_ ?_)) ht)
  · simpa only [proj_point] using project_near L hi
  · omega

theorem Scene.grade (h : Scene B l u d k n s b p z) (hj : d ≤ j) (hr : j ≤ r)
    (ht : Tower (Safe B p d l u) x j r) (he : Near x y 1) (f : Site L → ℝ) :
    |smooth B p d l u r f x - smooth B p d l u r f y| ≤
      buffer d j (level s b (carry p B (l++u)) f) x := by
  have := h.wide
  obtain ⟨v,w,hv,hw,hp⟩ := ht.anchor_path (by omega) hr he
  have hi := h.through hj hp f
  rw [hv,hw] at hi
  rw [buffer,add_mul]
  exact hi.trans (le_add_of_nonneg_right (mul_nonneg zero_le_one
    (mul_nonneg (zero_le_one.trans (tariff_ge _)) (sqrt_nonneg _))))

theorem Scene.screen (h : Scene B l u d k n s b p z) (hr : d ≤ r)
    {D : Finset (Site L)}
    (hD : ∀ i ∈ D, ∃ v w, proj L v = anchor (Safe B p d l u) r x ∧ proj L w = i ∧
      Walk (Geometry.side (Geometry.point x) (20*r) (SafeSet B p d l u)) v w)
    (f : Site L → ℝ) :
    Screen p B D (l++u) f (smooth B p d l u r f x)
      (buffer d r (level s b (carry p B (l++u)) f) x) := by
  intro l' u' he i hi ho
  obtain ⟨v,w,hv,rfl,hw⟩ := hD _ hi
  have hh := h.capture hw.last.2 he ho f
  have hm := h.through hr hw f
  rw [hv,abs_sub_comm] at hm
  rw [buffer,add_mul,one_mul,add_comm]
  apply (abs_sub_le _ (f (center B (proj L w))) _).trans
  have hy : Near x (proj L w) (20*r) := by simpa only [proj_point] using project_near L hw.last.1
  exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (around_mono (h.positive _) hy (by omega))) (zero_le_one.trans (tariff_ge _)))) hm

def excursion (z : ℝ) (r : ℕ) (G : M (Site L)) (x : Site L) :=
  2*(1-z)*around (2*r) (fun j => G j j) x

theorem excursion_pos {G : M (Site L)} (hg : ∀ i, 0 ≤ G i i) (hz : z ≤ 1)
    (r : ℕ) (x : Site L) : 0 ≤ excursion z r G x :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz)) (around_pos hg _ _)

theorem Scene.bypass (h : Scene B l u d k n s b p z) (hr : d ≤ r)
    (ht : Tower (Safe B p d l u) x r r) (hf : ∀ i, |f i| ≤ 1) (hx : x ∉ B) :
    let K := carry p B (l++u)
    let v := profile B z K f
    |v x - smooth B p d l u r v x| ≤
      buffer d r (level s b K v) x + excursion z r (res B z K) x := by
  intro K v
  have hh := h.wide
  obtain ⟨D,hd,hD⟩ := ht.enclose (by omega)
  have hs := h.screen hr hD v
  have hg : ∀ i, 0 ≤ res B z K i i := fun _ => res_positive h.flow.forward h.field _ _
  rcases hd with hd|⟨F,hi,hu,hb⟩
  · have he := hs (l++u) [] (by simp) x hd (by rwa [h.close])
    rw [carry,Matrix.one_mulVec] at he
    exact he.trans (le_add_of_nonneg_right (excursion_pos hg h.field.2.le _ _))
  have hc : |smooth B p d l u r v x| ≤ 1 := profile_abs h.flow h.field hf _
  have he := hs.control h.rate hb hc (buffer_pos _ _ _ _) h.field hf h.close hi hx
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => hg i))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr h.field.2.le))) _)

end Dyson.Core.Bridge
