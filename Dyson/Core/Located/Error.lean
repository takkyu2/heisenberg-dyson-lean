module
public import Dyson.Core.Located.Track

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

variable [NeZero q]
def faults (r n : ℕ) (S : Finset Point) (u : Room L q) (x : Site L) :=
  ∑ v ∈ S, ∑ i : Fin r, Ledger.one
    (u.1 ((u.1^i.val) (locate x v)) ≠ approximation n u ((u.1^i.val) (locate x v)))

theorem charges (r n : ℕ) (S : Finset Point) (u : Room L q) :
    ∑ x, faults r n S u x =
      ((S.card:ℝ)*r)*∑ x, Ledger.one (u.1 x ≠ approximation n u x) := by
  have he (v : Point) (i : Fin r) : ∑ x, Ledger.one
      (u.1 ((u.1^i.val) (locate x v)) ≠ approximation n u ((u.1^i.val) (locate x v))) =
      ∑ x, Ledger.one (u.1 x ≠ approximation n u x) :=
    Equiv.sum_comp ((Equiv.addRight (proj L v)).trans (u.1^i.val))
      (fun x => Ledger.one (u.1 x ≠ approximation n u x))
  rw [show ∑ x, faults r n S u x =
      ∑ v ∈ S, ∑ i : Fin r, ∑ x, Ledger.one
        (u.1 ((u.1^i.val) (locate x v)) ≠ approximation n u ((u.1^i.val) (locate x v))) by
      unfold faults;rw [sum_comm];exact sum_congr rfl fun _ _ => sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem fault_cap (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (r : ℕ) (S : Finset Point) :
    R (L:=L) (q:=q) s h (fun u x _ => faults r n S u x) ≤
      (S.card:ℝ)*r*Ledger.err s (n+1) := by
  rw [R_plain]
  simp_rw [charges]
  rw [OrbitLaw.scale,sum_clock,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => accuracy_site (L:=L) hs hh hq x)
    (by positivity : 0 ≤ (S.card:ℝ)*r)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem point_error (hh : 0 ≤ h) (r n : ℕ) (S : Finset Point) (u : Room L q) (x : Site L) :
    |cut h r u.1 (S.image (locate x)) - cut h r (approximation n u) (S.image (locate x))| ≤
      faults r n S u x := by
  let E := fun v : Point => ∃ i : Fin r,
    u.1 ((u.1^i.val) (locate x v)) ≠ approximation n u ((u.1^i.val) (locate x v))
  have ha : Ledger.one (∃ v ∈ S, E v) ≤ faults r n S u x := by
    unfold faults
    by_cases he : ∃ v ∈ S, E v
    · obtain ⟨v,hv,i,hi⟩ := he
      let Y (v : Point) (i : Fin r) := Ledger.one (u.1 ((u.1^i.val) (locate x v)) ≠
        approximation n u ((u.1^i.val) (locate x v)))
      apply le_trans _ (single_le_sum (s:=S) (f:=fun v => ∑ i, Y v i)
        (fun _ _ => sum_nonneg fun _ _ => Ledger.one_nn _) hv)
      apply le_trans _ (single_le_sum (s:=univ) (f:=Y v) (fun _ _ => Ledger.one_nn _) (mem_univ i))
      exact (Ledger.one_le _).trans_eq (by simp [Y,Ledger.one,hi])
    rw [Ledger.one,ite_eq_right he]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Ledger.one_nn _
  apply le_trans _ ha
  by_cases he : ∃ v ∈ S, E v
  · rw [Ledger.one,ite_eq_left he,abs_le]
    have ht := cut_unit hh r u.1 (S.image (locate x))
    have ht' := cut_unit hh r (approximation n u) (S.image (locate x))
    exact ⟨by linarith [ht.1,ht'.2],by linarith [ht.2,ht'.1]⟩
  have ht : ∀ v ∈ S, ∀ i : Fin r,
      u.1 ((u.1^i.val) (locate x v)) = approximation n u ((u.1^i.val) (locate x v)) :=
    fun v hv i => of_not_not fun h => he ⟨v,hv,i,h⟩
  rw [cut_congr h (g:=approximation n u) ?_,sub_self,abs_zero]
  · exact Ledger.one_nn _
  intro y hy i
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [← Equiv.Perm.coe_pow]
  have h (j : ℕ) (hj : j < r) :
      (u.1^j) (locate x v) = (approximation n u)^[j] (locate x v) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,iterate_succ_apply',← ih (by omega)]
      exact ht v hv ⟨j,by omega⟩
  exact h i.val i.isLt

def withSet (S : Finset Point) (G : Ω → ℝ) : Trial L q :=
  fun u x B => G (atSite u x) * allSeen (S.image (locate x)) B

theorem R_inner (s h : ℝ) (F : Trial L q) :
    R s h F = R s h (fun u x _ => draw h u.1 (F u x)) := by rw [R_plain,R_eq]

theorem R_probes (hs : 0 ≤ s) (hh : 0 ≤ h) (S : Finset Point)
    {G : Ω → ℝ} (hg : ∀ ω, |G ω| ≤ 1) (hq : n+1 ∣ q)
    (hm : ∀ (u : Room L q) (x : Site L), cut h r (probe n (atSite u x)) S =
      cut h r (approximation n u) (S.image (locate x))) :
    |R (L:=L) (q:=q) s h (withSet S G) -
      clock s h (fun u : Room L q =>
        G (Process.code u) * cut h r (probe n (Process.code u)) S)| ≤
      2*exp (-h)^r + (S.card:ℝ)*r*Ledger.err s (n+1) := by
  rw [R_inner,← R_local hs h (fun ω => G ω * cut h r (probe n ω) S)]
  apply (R_distance hs hh _ _).trans
  refine le_trans ?_ (add_le_add (R_const (q:=q) (L:=L) hs h _).le
    (fault_cap (L:=L) hs hh hq r S))
  rw [← R_plus]
  refine R_mono hs hh fun u x _ _ => ?_
  have he : withSet S G u x = G (atSite u x) • allSeen (S.image (locate x)) := rfl
  rw [he,map_smul,smul_eq_mul,← mul_sub,abs_mul,hm]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans
  exact (abs_sub_le _ _ _).trans
    (add_le_add (cutoff hh r (plain u.1) _) (point_error hh r n S u x))

end Dyson.Core.Located
