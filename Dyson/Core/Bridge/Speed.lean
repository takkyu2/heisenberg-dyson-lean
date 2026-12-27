module
public import Dyson.Core.Bridge.Drag

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

variable {l u v : Strip L} {g : Edge L × Bool} {n r : ℕ}

def col (A : M (Site L)) (x : Site L) := ∑ i, A i x

theorem col_step {A H : M (Site L)} (h : Below 1 A) (k : Below 1 H) (x y : Site L) :
    col A x * H x y ≤ col (A*H) y := by
  unfold col
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun j => A i j * H j y)
    (fun j _ => mul_nonneg (h.top _ _) (k.top _ _)) (mem_univ _)

theorem col_one {A : M (Site L)} (h : Below 1 A) (x : Site L) : 1 ≤ col A x := by
  refine le_trans ?_ (single_le_sum (f := fun j => A j x) (fun _ _ => h.top _ _) (mem_univ x))
  exact (Matrix.one_apply_eq x).ge.trans (h x x).2

theorem col_grow {A H : M (Site L)} (h : Below 1 A) (k : Below 1 H) (x : Site L) :
    col A x ≤ col (A*H) x :=
  (le_mul_of_one_le_right (zero_le_one.trans (col_one h x))
    ((Matrix.one_apply_eq _).ge.trans (k x x).2)).trans (col_step h k _ _)

theorem zone_move {U : Set (Edge L)} (hr : 0 < r) (h : zone r y ⊆ U) (ht : steps x y ≤ 1) :
    zone (r-1) x ⊆ U := by
  have hn : Near y x 1 := ((within x y).mono ht).symm
  intro e he
  apply h
  rcases he with he|he
  · exact Or.inl ((hn.trans he).mono (by omega))
  exact Or.inr ((hn.trans he).mono (by omega))

theorem shove_cost (hp : 0 ≤ p) {U : Set (Edge L)} (h : zone r y ⊆ U)
    (he : shove B g x = y) (hxy : x ≠ y) :
    2 ≤ surcharge U p g x y ∧ steps x y ≤ 1 := by
  have hh : g.2 = true ∧ Equiv.swap g.1.1 (tip g.1) x = y := by
    unfold shove flip at he
    split_ifs at he <;> simp_all only [Equiv.Perm.one_apply]
    tauto
  obtain ⟨hu,hv⟩ := hop_swap g.1 x (by rw [hh.2]; exact Ne.symm hxy)
  rw [hh.2] at hu hv
  have hg : g.1 ∈ U := by
    apply h
    by_cases hx : x = g.1.1
    · rw [hx,Equiv.swap_apply_left] at hh
      exact Or.inr (hh.2 ▸ Near.self _ _)
    by_cases hx' : x = tip g.1
    · rw [hx',Equiv.swap_apply_right] at hh
      exact Or.inl (hh.2 ▸ Near.self _ _)
    rw [Equiv.swap_apply_of_ne_of_ne hx hx'] at hh
    exact (hxy hh.2).elim
  refine ⟨?_,hv⟩
  rw [surcharge,ite_eq_left hg,premium,band,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_ne hxy,zero_add,smul_eq_mul,fired,ite_eq_left hh.1,Nat.cast_one]
  nlinarith

theorem boost_drag (hp : 0 ≤ p) {U : Set (Edge L)} (h : zone r y ⊆ U)
    (he : drag B l x = y) :
    (2:ℝ)^min r (steps x y) ≤ col (boostAt U p l) y := by
  induction l using List.reverseRecOn generalizing y r with
  | nil =>
    simp only [drag,Equiv.Perm.one_apply] at he
    rw [he,steps_self,_root_.min_zero,pow_zero]
    exact col_one (boost_major U hp _) _
  | append_singleton l g ih =>
    rw [drag_append,drag,drag,one_mul,Equiv.Perm.mul_apply] at he
    by_cases hh : drag B l x = y
    · rw [boost_append]
      exact (ih h hh).trans (col_grow (boost_major U hp _) (boost_major U hp _) _)
    by_cases hr : r = 0
    · rw [hr,zero_min,pow_zero]; exact col_one (boost_major U hp _) _
    obtain ⟨hc,ht⟩ := shove_cost hp h he hh
    have hm := ih (zone_move (Nat.pos_of_ne_zero hr) h ht) rfl
    have hd := steps_triangle x (drag B l x) y
    have hi : min r (steps x y) ≤ min (r-1) (steps x (drag B l x)) + 1 := by omega
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans
    rw [pow_succ,boost_append,show boostAt U p [g] = surcharge U p g by simp [boostAt]]
    exact (mul_le_mul hm hc (by norm_num) (zero_le_one.trans
      (col_one (boost_major U hp _) _))).trans (col_step (boost_major U hp _) (surcharge_major U hp _) _ _)

def slow (p : ℝ) (r : ℕ) (l : Strip L) (x : Site L) :=
  col (boostAt (zone r x) p l) x < 2^r

theorem slow.origin (hp : 0 ≤ p) (h : slow p r (l++u) y) (he : drag B l x = y) :
    Near x y r := by
  rw [slow,boost_append] at h
  have hh := ((boost_drag hp (Set.Subset.rfl (s := zone r y)) he).trans
    (col_grow (boost_major _ hp _) (boost_major _ hp _) _)).trans_lt h
  have ht := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh
  exact (within x y).mono (by omega)

theorem slow.prefix (hp : 0 ≤ p) (h : p ≤ 1/2) (hs : p*n ≤ s)
    (he : edges (l++u) = rounds L n) (hm : marks (l++u) ≤ n)
    (hy : slow p r (l++u) y) (B : Finset (Site L)) :
    ∃ x, Near x y r ∧ floorAt s ≤ carry p B l x y := by
  obtain ⟨x,hx,hh⟩ := prefix_floor hp h hs he hm B y
  exact ⟨x,hy.origin hp hx,hh⟩

theorem zones_disjoint {x y : Site L} (h : ¬ Near x y (2*r+1)) :
    Disjoint (zone r x) (zone r y) := by
  refine Set.disjoint_left.mpr fun e he hf => h ?_
  have ht : Near e.1 (tip e) 1 := (within e.1 (tip e)).mono (steps_tip _)
  rcases he with he|he <;> rcases hf with hf|hf
  · exact (he.trans hf.symm).mono (by omega)
  · exact (he.trans (ht.trans hf.symm)).mono (by omega)
  · exact (he.trans (ht.symm.trans hf.symm)).mono (by omega)
  exact (he.trans hf.symm).mono (by omega)

end Dyson.Core.Bridge
