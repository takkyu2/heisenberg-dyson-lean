module
public import Dyson.Core.Symmetric.Invariant
public import Dyson.Core.Boxes.Frame

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]
open Boxes
variable [DecidableEq ι] {p : Site L → ι} {R : ℕ} {G : Op (Site L)}

def count (p : Site L → ι) (i : ι) : ℝ := (cell p i).card

theorem counts (p : Site L → ι) : ∑ i, count p i = (L:ℝ)^3 := by
  simpa only [count,sum_const,nsmul_eq_mul,mul_one,card_univ,volume,Nat.cast_pow] using
    Boxes.split p (fun _ => (1:ℝ))

theorem bit_eq (σ : Spin α) (x : α) : bit σ x = 1/2 + charge (σ x)/2 := by
  cases h : σ x <;> norm_num [bit,charge,h]

theorem ratio_total (hp : Frame R p) (σ : Spin (Site L)) :
    ∑ i, count p i * ratio (cell p i) σ = (L:ℝ)^3/2 + mag σ := by
  have hh (i : ι) : count p i * ratio (cell p i) σ = ∑ x ∈ cell p i, bit σ x := by
    unfold count ratio
    have hi := hp.card_pos i
    exact mul_div_cancel₀ _ (by positivity)
  simp only [hh]
  rw [Boxes.split]
  simp only [bit_eq,sum_add_distrib,sum_const,card_univ,volume,
    nsmul_eq_mul,Nat.cast_pow,← sum_div,mag]
  ring

theorem ratio_convex (hp : Frame R p) (k : ℕ) (σ : Spin (Site L)) :
    (L:ℝ)^3 * (1/2 + mag σ/(L:ℝ)^3)^k ≤
    ∑ i, count p i * ratio (cell p i) σ ^ k := by
  have hj := (convexOn_pow k).map_sum_le (w := fun i => count p i/(L:ℝ)^3)
    (p := fun i => ratio (cell p i) σ) (fun _ _ => by unfold count; positivity)
    (by rw [← sum_div,counts,div_self (volume_pos L).ne'])
    (fun i _ => (ratio_bounds _ _).1)
  simp only [smul_eq_mul,div_mul_eq_mul_div,← sum_div,ratio_total hp] at hj
  rw [add_div,div_right_comm,div_self (volume_pos L).ne'] at hj
  rw [mul_comm]
  exact (le_div_iff₀ (volume_pos L)).mp hj

theorem lower_diag (hg : Part G) (he : level (Site L) q * G = G)
    (f : Spin (Site L) → ℝ) (hl : ∀ σ, mag σ = q → a ≤ f σ) : a ≤ avg G (rd f) := by
  rw [avg_apply,le_div_iff₀ hg.pos,size,Matrix.trace,Matrix.trace]
  simp only [Matrix.diag_apply,Complex.re_sum,Finset.mul_sum,mul_diagonal,
    rd,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply sum_le_sum
  intro σ _
  by_cases h : mag σ = q
  · have hn : 0 ≤ (G σ σ).re := by simpa only [value,change_one] using hg.state.2.2 1 σ
    rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (hl σ h) hn
  · have hz := congrArg (fun A : Op (Site L) => A σ σ) he
    simp [level,Quantum.cut,h] at hz
    simp [← hz]

def boxes (p : Site L → ι) (k : ℕ) (i : ι) := Q (cell p i) k

theorem floor_bound (hp : Frame R p) (hg : Part G) (hv : invariant G)
    (hr : sphere (Site L) r * G = G) {u : ι → ℝ}
    (hu : ∀ i, G * boxes p k i = (u i:ℂ) • G) :
    (L:ℝ)^3 * (1/2 + radius r/(L:ℝ)^3)^k ≤ ∑ i, count p i * u i ∧
    ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
  let F := level (Site L) (radius r) * G
  have hf : Part F := hg.top hv hr
  have he : level (Site L) (radius r) * F = F := by
    simp only [F,level,← mul_assoc,cut_idem]
  have hh (i : ι) : avg F (Q (cell p i) k) = u i := by
    apply avg_eigen hf.pos
    change (level (Site L) (radius r)*G)*boxes p k i = _
    rw [mul_assoc,hu,Matrix.mul_smul]
  have hb (i : ι) := Q_bounds hf.state (cell p i) k
  simp only [hh] at hb
  constructor
  · refine le_trans ?_ (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i).1
      (by unfold count; positivity : 0 ≤ count p i)))
    simp only [← smul_eq_mul (α := ℝ),← map_smul,← map_sum,rd_scale,rd_sum]
    apply lower_diag hf he
    intro σ hσ
    simpa only [hσ,smul_eq_mul] using ratio_convex hp k σ
  · intro i
    exact ⟨le_trans (lower_diag hf he _ (fun σ _ => pow_nonneg (ratio_bounds _ _).1 k))
      (hb i).1,(hb i).2⟩

end Dyson.Core.Symmetric
