module
public import Dyson.Bloch.Power
public import Dyson.Core.Pass.Return

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

def area (r : ℕ) (v : Site L → ℝ) (i : Site L) :=
  localSum (v ∘ proj L) r (point i)

theorem area_eq (r : ℕ) (v : Site L → ℝ) (i : Site L) :
    area r v i = ∑ x ∈ cube 0 r, v (i+proj L x) := by
  rw [area,localSum,← translate_cube,Finset.sum_image (add_right_injective _).injOn]
  simp

theorem area_sum (r : ℕ) (v : Site L → ℝ) : ∑ i, area r v i = vol r * ∑ j, v j := by
  simp only [area_eq]
  rw [sum_comm]
  have ht (x) : ∑ i, v (i+proj L x) = ∑ i, v i := Equiv.sum_comp (Equiv.addRight _) v
  simp [ht]

theorem area_add (r : ℕ) (v w : Site L → ℝ) (i : Site L) :
    area r (fun j => v j + w j) i = area r v i + area r w i := by
  simp [area_eq,sum_add_distrib]

theorem area_scale (r : ℕ) (v : Site L → ℝ) (i : Site L) (b : ℝ) :
    area r (fun j => b*v j) i = b * area r v i := by simp [area_eq,Finset.mul_sum]

theorem area_const (r : ℕ) (b : ℝ) (i : Site L) :
    area r (fun _ => b) i = vol r*b := by simp [area_eq]

theorem area_exchange {α : Type} [Fintype α] (r : ℕ) (v : α → Site L → ℝ) (i : Site L) :
    ∑ x, area r (v x) i = area r (fun j => ∑ x, v x j) i := by
  simp only [area_eq]; rw [sum_comm]

theorem area_mono {v w : Site L → ℝ} (r : ℕ) (i : Site L)
    (h : ∀ j, v j ≤ w j) : area r v i ≤ area r w i := by
  simp only [area_eq]
  exact sum_le_sum fun _ _ => h _

theorem area_pos {v : Site L → ℝ} (h : ∀ j, 0 ≤ v j) (r : ℕ) (i : Site L) :
    0 ≤ area r v i := by rw [area_eq]; exact sum_nonneg fun _ _ => h _

theorem area_ge {v : Site L → ℝ} (h : ∀ j, 0 ≤ v j) {r : ℕ} {i j : Site L}
    (he : Near i j r) : v j ≤ area r v i := by
  obtain ⟨x,hx,rfl⟩ := near_iff.mp he
  rw [area_eq]
  exact single_le_sum (f := fun p => v (i+proj L p)) (fun _ _ => h _) (mem_cube.mpr hx)

theorem near_tip (e : Edge L) : Near e.1 (tip e) 1 := by
  rw [near_iff]
  refine ⟨Pi.single e.2 1,?_,?_⟩
  · intro i; by_cases hi : i = e.2 <;> simp [hi]
  · unfold tip unitStep
    congr 1; funext i
    change (((Pi.single e.2 (1:ℤ) : Point) i:ℤ):ZMod L) = _
    by_cases hi : i = e.2 <;> simp [hi]

def fill (B : Finset (Site L)) (i : Site L) : Site L :=
  if i ∈ B then
    if h : ∃ j, Near i j 60 ∧ j ∉ B then Classical.choose h else i
  else i

theorem fill_self {B : Finset (Site L)} {i : Site L} (hi : i ∉ B) : fill B i = i := by
  simp [fill,hi]

theorem fill_near (B : Finset (Site L)) (i : Site L) : Near i (fill B i) 60 := by
  unfold fill; split_ifs
  next _ h => exact (Classical.choose_spec h).1
  all_goals exact Near.self _ _

theorem fill_open {B : Finset (Site L)} {i j : Site L} (hij : Near i j 1) {n : ℕ}
    (h : Good (point i) 200 n B) : fill B j ∉ B := by
  by_cases hj : j ∈ B
  · obtain ⟨a,ha,he⟩ := near_iff.mp hij
    have hn : near (point i) (point i+a) 1 := by simpa using ha.shift (point i)
    obtain ⟨x,hx,hf⟩ := crossing (d := 20) (by decide) (h.2.1.start.restrict hn (by decide))
    have hh : ∃ k, Near j k 60 ∧ k ∉ B := by
      refine ⟨proj L x,?_,hf.opened⟩
      simpa only [map_add,proj_point,he] using project_near L hx
    rw [fill,ite_eq_left hj,dite_eq_left hh]
    exact (Classical.choose_spec hh).2
  · rwa [fill_self hj]

theorem fill_path {B : Finset (Site L)} {e : Edge L} {n : ℕ}
    (h : Good (point e.1) 200 n B) (f : Site L → ℝ) :
    (f (fill B e.1) - f (fill B (tip e)))^2 ≤
      vol 200 * area 200 (Geometry.density B f) e.1 := by
  have hh (j : Site L) (he : Near e.1 j 1) :
      ∃ x, near (point e.1) x 61 ∧ proj L x = fill B j ∧ reaches (holes B) 20 x := by
    obtain ⟨x,hx,hg⟩ := near_iff.mp (he.trans (fill_near B j))
    have hn : near (point e.1) (point e.1+x) 61 := by simpa using hx.shift (point e.1)
    have hm : proj L (point e.1+x) = fill B j := by rw [map_add,proj_point,hg]
    exact ⟨_,hn,hm,h.1 _ (mem_cube.mpr (hn.mono (by decide))) (by
      rw [holes,hm]; exact fill_open he h)⟩
  obtain ⟨i,hi,hp,hu⟩ := hh e.1 (Near.self _ _)
  obtain ⟨j,hj,hq,hv⟩ := hh (tip e) (near_tip _)
  have hw := connect (h.2.1.start.smaller (show 200 ≤ 20*200 by decide)) (by decide)
    hu (hu.long_inside hi (by decide)) (hv.long_inside hj (by decide)) (hi.mono (by decide))
  simpa only [Function.comp_apply,hp,hq,area] using (hole_gradient B f).path hw

end Dyson.Bloch
