module
public import Dyson.Core.Labels.Window

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}
open Dyson.Core.Geometry Process MeasureTheory
variable [NeZero q] {μ : ProbabilityMeasure Ω}
variable {v : Point}

def marks (w : ι → Point) (x : Site L) (B : Finset (Site L)) (i : ι) :=
  decide (x+proj L (w i) ∉ B)
def shortMarks (r n : ℕ) (w : ι → Point) (ω : Ω) (i : ι) :=
  decide (Far r (probe n ω) (w i))
def full (w : ι → Point) (ω : Ω) (i : ι) := decide (hole ω (w i))
def stretch (r : ℕ) (w : ι → Point) (ω : Ω) (i : ι) :=
  decide (Far r (motor ω) (w i))

variable {F : Ω → (ι → Bool) → ℝ} {w : ι → Point}

theorem R_distance (hs : 0 ≤ s) (hh : 0 ≤ h) (F G : Trial L q) :
    |R s h F - R s h G| ≤ R s h (fun u x B => |F u x B - G u x B|) := by
  rw [← map_sub,abs_le]
  refine ⟨neg_le.mp ?_,R_mono hs hh (fun _ _ _ _ => le_abs_self _)⟩
  rw [← map_neg]
  exact R_mono hs hh fun _ _ _ _ => neg_le_abs _

theorem comparing (hf : ∀ ω b, |F ω b| ≤ 1) (w : ι → Point)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (hl : r*(n+1) < L) :
    |R (L:=L) (q:=q) s h (fun u x B => F (atSite u x) (marks w x B)) -
      clock s h (fun u : Room L q =>
        F (Process.code u) (shortMarks r n w (Process.code u)))| ≤
      Fintype.card ι * (2*(bulk r s h L - 2*mL L s h + 2*h*r + r*Ledger.err s (n+1))) := by
  rw [← R_local hs h (fun ω => F ω (shortMarks r n w ω))]
  apply (R_distance hs hh _ _).trans
  let D (i : ι) (u : Room L q) (x : Site L) (B : Finset (Site L)) :=
    |mobile (x+proj L (w i)) B - guess r n (atSite u x) (w i)|
  apply le_trans (b:=R s h (fun u x B => ∑ i, (2:ℝ) * D i u x B))
  · apply R_mono hs hh
    intro u x B _
    have hp (i) : 0 ≤ 2*D i u x B := mul_nonneg (by norm_num) (abs_nonneg _)
    by_cases he : marks w x B = shortMarks r n w (atSite u x)
    · rw [he,sub_self,abs_zero];exact sum_nonneg fun i _ => hp i
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine le_trans ?_ (single_le_sum (s:=univ) (fun i _ => hp i) (mem_univ i))
    have hb : D i u x B = 1 := by
      simp only [marks,shortMarks] at hi
      unfold D mobile guess flag Ledger.one
      split_ifs <;> simp_all
    rw [hb]
    linarith [abs_sub (F (atSite u x) (marks w x B))
      (F (atSite u x) (shortMarks r n w (atSite u x))),hf (atSite u x) (marks w x B),
      hf (atSite u x) (shortMarks r n w (atSite u x))]
  rw [R_sum]
  have hi (i) : R s h (fun u x B => 2*D i u x B) ≤
      2*(bulk r s h L - 2*mL L s h + 2*h*r + r*Ledger.err s (n+1)) := by
    change R s h ((2:ℝ) • D i) ≤ _
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (shifted_cost hs hh hq hl _) (by norm_num)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using (sum_le_sum (s:=univ) fun i _ => hi i)

end Dyson.Core.Labels
