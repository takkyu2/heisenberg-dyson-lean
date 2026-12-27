module
public import Dyson.Core.Symmetric.Tags
public import Dyson.Core.Layers.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

variable {A B G : Op α}

theorem invariant.commZ (h : invariant A) : Commute A (Mz α) := by
  rw [← copies_sz]; exact h _

theorem invariant.sphere (h : invariant A) (r : ℝ) : Commute A (Angular.sphere α r) :=
  proj_commute C_hermitian (commute_C_of_all (h _) (h _) h.commZ) _

theorem invariant.level (h : invariant A) (r : ℝ) : Commute A (Angular.level α r) :=
  cut_commute h.commZ r

theorem invariant.proj (h : invariant A) (ha : A.IsHermitian) (r : ℝ) :
    invariant (Quantum.proj ha r) := fun T => (proj_commute ha (h T).symm r).symm

theorem invariant.mul (h : invariant A) (g : invariant B) : invariant (A*B) :=
  fun T => (h T).mul_left (g T)

theorem Q_invariant (D : Finset α) (k : ℕ) : invariant (Q D k) := by
  intro T
  exact (Commute.sum_left _ _ _ (fun t _ =>
    (Commute.sum_left _ _ _ (fun f _ => rep_invnt f.val T)).smul_left _)).smul_left _

theorem Q_disjoint (hd : Disjoint D P) (k : ℕ) : Commute (Q D k) (Q P k) := by
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro t _
  apply Commute.sum_right
  intro u _
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro f _
  apply Commute.sum_right
  intro g _
  exact rep_disjoint f g (Disjoint.mono (tags_subset t) (tags_subset u) hd)

structure Part (G : Op α) : Prop where
  herm : star G = G
  idem : G*G = G
  pos : 0 < size G

theorem Part.state (h : Part G) : State G := by
  refine ⟨h.herm,h.pos,?_⟩
  have hg : G.IsHermitian := h.herm
  intro W i
  apply (sq_nonneg (value W G i)).trans
  simpa only [sq,h.idem] using square_positive hg W i

theorem Part.restrict (hg : Part G) (ha : star A = A) (hi : A*A = A)
    (hc : Commute G A) (hp : 0 < size (A*G)) : Part (A*G) := by
  refine ⟨by rw [star_mul,hg.herm,ha,hc.eq],?_,hp⟩
  rw [mul_assoc,← mul_assoc G,hc.eq,mul_assoc A G,hg.idem,← mul_assoc,hi]

theorem Part.choose (hg : Part G) (ha : A.IsHermitian) (hc : Commute G A) :
    ∃ t, Part (proj ha t * G) := by
  by_contra! hn
  have hh := sum_nonpos (s := values ha.eigenvalues) (f := fun t => size (proj ha t*G))
    (fun t _ => le_of_not_gt fun h => hn t
      (hg.restrict (proj_star ha t) (proj_idem ha t) (proj_commute ha hc t) h))
  rw [show (∑ t ∈ values ha.eigenvalues, size (proj ha t*G)) = size G by
    simp only [size,← Complex.re_sum,← trace_sum,← Finset.sum_mul,proj_sum,one_mul]] at hh
  exact hg.pos.not_ge hh

theorem Part.top (hg : Part G) (hv : invariant G) (hr : sphere α r * G = G) :
    Part (level α (radius r)*G) := by
  let w := fun q => size (level α q*G)
  have hw (q : ℝ) : w q = size (sector α r q * G) := by
    rw [sector,(sphere_level _ _).eq,mul_assoc,hr]
  have ht (q : ℝ) : r = q*(q+1) ∨ w q = w (q+1) := by
    rcases ladder_trace (hv raise).symm r q with he|he
    · exact Or.inl he
    · right; rw [hw,hw,size,size,he]
  have hb (q : ℝ) (h : (Fintype.card α:ℝ)/2 < |q|) : w q = 0 := by
    have hn : q ∉ values (mag (α := α)) := by
      intro hq
      obtain ⟨σ,_,rfl⟩ := mem_image.mp hq
      exact h.not_ge (mag_bound σ)
    simp [hw,sector_level_off r hn,size]
  have hp : ∃ q, 0 < w q := by
    by_contra! h
    have he := sum_nonpos (s := values (mag (α := α))) fun q _ => h q
    simp only [w,level,size,← Complex.re_sum,← trace_sum,← Finset.sum_mul,Quantum.cut_sum,one_mul] at he
    exact hg.pos.not_ge he
  obtain ⟨q,hq⟩ := hp
  obtain ⟨_,_,⟨n,hn,hu⟩,_⟩ := ladder_classification ht hb hq.ne'
  refine hg.restrict (cut_star _ _) (cut_idem _ _) (hv.level _) ?_
  show 0 < w (radius r)
  rw [← hn,hu _ le_rfl]
  exact hq

end Dyson.Core.Symmetric
