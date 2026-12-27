module
public import Dyson.Core.Pointed.Approx

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}

abbrev Field := (M : Model) → Root M → ℝ

def fromPattern (G : Pattern → ℝ) : Field := fun _ a => G (stamp a)
def dev (A B : Field) (M : Model) := M.pool (fun a => |A M a - B M a|)

def Observable (φ : Filter Model) (A : Field) :=
  ∀ ε > 0, ∃ G : Pattern → ℝ, Cyl G ∧ ∀ᶠ M in φ, dev A (fromPattern G) M < ε

theorem dev_triangle (A B C : Field) (M : Model) :
    dev A C M ≤ dev A B M + dev B C M := by
  unfold dev
  rw [← Avg.add];exact M.pool.mono fun _ => abs_sub_le _ _ _

theorem Cyl.observable (hg : Cyl G) : Observable φ (fromPattern G) :=
  fun _ he => ⟨G,hg,Eventually.of_forall fun M => by simpa [dev] using he⟩

theorem Observable.close (h : ∀ ε > 0, ∃ B : Field, Observable φ B ∧ ∀ᶠ M in φ, dev A B M < ε) :
    Observable φ A := by
  intro ε he
  obtain ⟨B,hB,hb⟩ := h (ε/2) (half_pos he)
  obtain ⟨G,hg,ht⟩ := hB (ε/2) (half_pos he)
  refine ⟨G,hg,?_⟩
  filter_upwards [hb,ht] with M hu hv
  exact (dev_triangle _ _ _ _).trans_lt ((add_lt_add hu hv).trans_eq (add_halves _))

theorem dev_bound (hC : 0 ≤ C) (hf : ∀ d u, |f d u| ≤ C)
    (hk : k ∣ M.q) (hL : 2*(Bins.radius r+1)<M.L) (hs : M.temp=s) :
    dev (fun _ => expect f) (fromPattern (predict k (Bins.radius r) s f)) M ≤
      2*C*(error s k (Fintype.card (Window (Bins.radius r))) + loss s r) +
      C*mismatch k (Bins.radius r) s M := by
  apply (M.pool.mono (predict_bound hC hf hk hL s)).trans
  rw [Avg.add,Avg.scale,Avg.const]
  have he := exceptional M (hk.trans M.fine) r
  rw [hs] at he
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

theorem Fine.observable (H : Fine s φ) (hc : ∀ v, Cyl (f v)) (hC : 0 ≤ C)
    (hf : ∀ d u, |f d u| ≤ C) : Observable φ (fun _ => expect f) := by
  intro ε he
  have h₁ := (loss_zero s).const_mul (2*C)
  rw [mul_zero] at h₁
  obtain ⟨r,hr⟩ := (h₁.eventually (gt_mem_nhds he)).exists
  let R := Bins.radius r
  have h₂ := ((error_zero s (Fintype.card (Window R))).add_const (loss s r)).const_mul (2*C)
  rw [zero_add] at h₂
  obtain ⟨k,hk,hk'⟩ := ((h₂.eventually (gt_mem_nhds hr)).and
    (eventually_gt_atTop 0)).exists
  have : NeZero k := ⟨hk'.ne'⟩
  have h₃ := ((H.mismatch k R).const_mul C).const_add
    (2*C*(error s k (Fintype.card (Window R))+loss s r))
  rw [mul_zero,add_zero] at h₃
  refine ⟨predict k R s f,prediction hc _ _ _,?_⟩
  filter_upwards [H.bin k,H.side.eventually (eventually_gt_atTop (2*(R+1))),H.time,
    h₃.eventually (gt_mem_nhds hk)] with M hm hL ht hv
  exact (dev_bound hC hf hm hL ht).trans_lt hv

end Dyson.Core.Pointed
