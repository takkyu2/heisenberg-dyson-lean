module
public import Dyson.Core.Cross.Entry

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}
open scoped Kronecker
variable {T : Two}

theorem double_mean (hs : 0 ≤ s) (U : BasisChange Bool)
    (g : Spin (Site L) × Spin (Site L) → ℝ) :
    avg (exp (base L s)) (change (jointBasis (big (Site L) U) (big (Site L) U)) (rd g)) =
      ∑ τ, (∑ σ, spinLaw s 0 σ * g (σ,τ)) * spinLaw s 0 τ := by
  have hv := (torusOp_hermitian L s 0).exp
  rw [base,together,separated,pair_measure hv hv]
  simp only [measurement hs]
  exact sum_congr rfl fun τ _ => by simp [atSite,mul_ite]

theorem coupled_mgf (hs : 0 ≤ s) (hc : Uniform s) (u v : Point) (ht : Axis T) (hε : 0 < ε) :
    ∃ a > 0, ∀ᶠ n in atTop, ∀ b : ℝ, |b| ≤ 1 →
      avg (exp (base (side n) s)) (exp (a • b • couple T u v (side n))) ≤
        Real.exp (a*ε*(side n:ℝ)^3) := by
  obtain ⟨U,rfl⟩ := ht
  obtain ⟨a,ha,h⟩ := mgf hs hc (-u) hε
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with n hn
  intro b hb
  rw [coupled,exp_change_scale,double_mean hs]
  refine le_trans ?_ (show ∑ τ : Spin (Site (side n)), Real.exp (a*ε*(side n:ℝ)^3) *
      spinLaw s 0 τ ≤ _ by rw [← Finset.mul_sum,spinLaw_total hs,mul_one])
  exact sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right
    (hn (fun x => charge (τ (project v x))) (by simp) b hb) (spinLaw_pos hs 0 _).le

def loss (s : ℝ) (A : Doubled L) :=
  logZ (base L s) - (logZ A + avg (exp A) (base L s - A))

theorem loss_pos {A : Doubled L} (ha : A.IsHermitian) (s : ℝ) : 0 ≤ loss s A :=
  sub_nonneg.mpr (tangent ha (base_h _ _))

abbrev Family := (n : Size) → Doubled n.val

abbrev even (n : ℕ) : Size := ⟨side n,by have := side_ge n; omega⟩

def Quiet (s : ℝ) (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ n in atTop, ∀ A : Doubled (side n), A.IsHermitian →
      |avg (exp A) (F (even n))| ≤ ε*(side n:ℝ)^3 + c * loss s A

theorem expectation {A B : Doubled L} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : 0 < a) {x : ℝ}
    (h : ∀ b : ℝ, |b| ≤ 1 → avg (exp (base L s)) (exp (a • b • B)) ≤ Real.exp (a*x)) :
    |avg (exp A) B| ≤ x + a⁻¹ * loss s A := by
  have hu (b : ℝ) (he : |b| ≤ 1) : b * avg (exp A) B ≤ x + a⁻¹ * loss s A := by
    have ht := (hb.smul (IsSelfAdjoint.all b)).smul (IsSelfAdjoint.all a)
    have hf := tangent_gt ha (base_h L s) ht
    have hv := (trExp_pos ((base_h L s).add ht)).trans_le (golden (base_h L s) ht)
    have hh := Real.log_le_log (show 0 < avg (exp (base L s)) (exp (a • b • B)) by
      rw [avg_apply]; exact div_pos hv (trExp_pos (base_h L s))) (h b he)
    rw [Real.log_exp] at hh
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hf
    rw [← sub_le_iff_le_add' ,← div_eq_inv_mul,le_div_iff₀ hp,loss]
    linarith
  exact abs_le.mpr ⟨by linarith [hu (-1) (by norm_num)],by linarith [hu 1 (by norm_num)]⟩

theorem quiet_pair (hs : 0 ≤ s) (hc : Uniform s) (u v : Point) (ht : Axis T) :
    Quiet s (fun n => couple T u v n.val) := by
  intro ε hε
  obtain ⟨a,ha,h⟩ := coupled_mgf hs hc u v ht hε
  refine ⟨a⁻¹,by positivity,?_⟩
  filter_upwards [h] with n hn
  exact fun A hA => expectation hA (couple_h ht u v _) ha
    (fun b hb => by rw [← mul_assoc]; exact hn b hb)

end Dyson.Core.Cross
