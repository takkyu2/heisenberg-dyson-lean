module
public import Dyson.Core.Located.Match

@[expose] public section
noncomputable section
namespace Dyson.Core.Located
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw Labels Dyson.Core.Geometry Process
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {a : Lift α} {B : Finset α} {l : Filter I} {w : ι → Point}

theorem cut_congr {f g : α → α} (h : ℝ) {S : Finset α}
    (he : ∀ x ∈ S, ∀ i : Fin r, f^[i.val] x = g^[i.val] x) :
    cut h r f S = cut h r g S := by
  simpa using match_cut (r:=r) h S f g id (D:=Set.univ) injective_id.injOn
    (fun _ _ => trivial) (fun _ _ _ => trivial) he

theorem local_cut (h : ℝ) (r n : ℕ) (S : Finset Point) :
    Local (fun ω => cut h r (probe n ω) S) := by
  choose T hT using fun i : S × Fin r => iter_local i.1.val n i.2.val
  refine ⟨univ.biUnion T,fun x y he => cut_congr h (fun a ha i => ?_)⟩
  exact hT (⟨a,ha⟩,i) x y (fun j hj => he j (mem_biUnion.mpr ⟨_,mem_univ _,hj⟩))

def locate (x : Site L) (v : Point) := x+proj L v

theorem probed (u : Room L q) (n : ℕ) (x : Site L) (v : Point) :
    locate x (probe n (atSite u x) v) = approximation n u (locate x v) := by
  have he (v) : locate x v = proj L (Geometry.point x + v) := by simp [locate]
  rw [he,he,projects,probe_shift]
  rfl

theorem match_in (h : ℝ) (r n : ℕ) (S : Finset Point) :
    ∀ᶠ j in atTop, ∀ (q : ℕ) (u : Room (side j) q) (x : Site (side j)),
      cut h r (probe n (atSite u x)) S =
        cut h r (approximation n u) (S.image (locate x)) := by
  have hx : ∀ᶠ b in atTop, ∀ v ∈ (S : Set Point), near 0 v b := by
    rw [eventually_all_finite S.finite_toSet]
    intro v _
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (v i).natAbs] with b hb
    simp only [Pi.zero_apply];omega
  obtain ⟨b,hb⟩ := hx.exists
  filter_upwards [eventually_gt_atTop (2*(b+r*(n+1)))] with j hj
  intro q u x
  apply match_cut (D:=↑(cube 0 (b+r*(n+1))))
  · exact fun a ha c hc he => proj_inj (by unfold side;omega) 0 ha hc (add_left_cancel he)
  · exact fun a ha => mem_cube.mpr ((hb a ha).mono (by omega))
  · exact fun a ha i => mem_cube.mpr ((hb a ha).trans
      ((near_iter _ _ _ _).mono (Nat.mul_le_mul_right _ i.isLt.le)))
  intro v _ i
  exact Function.Semiconj.iterate_right (fun v => probed u n x v) i.val v

end Dyson.Core.Located
