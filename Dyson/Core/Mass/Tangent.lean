module
public import Dyson.Core.Mass.Insert

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}
variable {D : Finset (Site L)} {K : Reg (Site L)} {f : Perm (Site L) → ℝ}
variable {q : ι → ℝ} {w : Finset ι → ℝ}

def poly (q : ι → ℝ) (J : Finset ι) := ∏ i ∈ J, (1-q i)

theorem tangent_prod (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2) (J : Finset ι) (t : ℝ) :
    (1+t) ≤ Real.exp t * poly q J + 2 * ∑ i ∈ J, q i := by
  have hh (i) : Real.exp (-2 * q i) ≤ 1 - q i := by
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have he := hq i
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*q i))
      (by linarith : 0 ≤ 1-q i)]
  have he : Real.exp (t - 2 * ∑ i ∈ J, q i) ≤ Real.exp t * poly q J := by
    rw [sub_eq_add_neg,← neg_mul,Finset.mul_sum,Real.exp_add,Real.exp_sum]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i _ => hh i)) (Real.exp_pos _).le
  linarith [Real.add_one_le_exp (t-2 * ∑ i ∈ J, q i)]

def markedW (p : Site L → ι) (k : ℕ) (b a s : ℝ) (J : Finset ι) (π : Perm (Site L)) :=
  weights s (record p k b a s J) π

theorem marked_total (p : Site L → ι) (k : ℕ) (b a s : ℝ) (π : Perm (Site L)) :
    ∑ J ∈ univ.powerset, markedW p k b a s J π = base s π := by
  simp only [markedW,base,weights,← sum_div,← Finset.sum_mul,← Matrix.sum_apply,record_total]

theorem marked_first (p : Site L → ι) (k : ℕ) (b a s : ℝ) (π : Perm (Site L)) (i : ι) :
    (∑ J ∈ univ.powerset, if i ∈ J then markedW p k b a s J π else 0) =
    b * weights s (tagger (cell p i) k * (safeK p a {i} * free L (s-a))) π := by
  have he := congrArg (fun K => weights s K π) (record_first p k b a s i)
  simp only [weights,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,
    Finset.sum_div,mul_assoc,mul_div_assoc] at he
  have hx (J : Finset ι) : (if i ∈ J then record p k b a s J else 0) π 1 =
      if i ∈ J then record p k b a s J π 1 else 0 := by split <;> rfl
  simpa only [hx,Matrix.zero_apply,ite_mul,zero_mul,ite_div,zero_div,
    markedW,weights,mul_div_assoc] using he

def tilted (L : ℕ) [NeZero L] (s : ℝ) (r : ℕ) (l : ℝ) :=
  ∑ π : Perm (Site L), base s π * tilt r l π

theorem tilted_lower (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hl : 0 ≤ l) (r : ℕ) :
    Real.exp (-l) ≤ tilted L s r l := by
  have he := sum_le_sum (s := univ) (fun π _ =>
    mul_le_mul_of_nonneg_left (tilt_bounds hl r π).1 (base_pos (L := L) hs π))
  rwa [← Finset.sum_mul,base_total L hs,one_mul] at he

theorem marked_product (p : Site L → ι) (k : ℕ) (hb : b ≠ 0) (a s : ℝ) (q : ι → ℝ) :
    ∑ π, ∑ J ∈ univ.powerset, poly (fun i => q i/b) J * markedW p k b a s J π =
      (trace (insertion p k a s q)).re / Z L s := by
  rw [(record_prod p k hb a s q).trace]
  simp only [poly,markedW,weights,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.sum_div,mul_assoc,mul_div_assoc]

theorem first_tangent (hw : ∀ J, 0 ≤ w J) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2)
    (ht : 0 ≤ h) (hu : h ≤ 1) (t : ℝ) :
    (1+t) * ((∑ J ∈ univ.powerset, w J) * h) ≤
      Real.exp t * (∑ J ∈ univ.powerset, poly q J * w J) +
      2 * ∑ i, q i * ((∑ J ∈ univ.powerset, if i ∈ J then w J else 0) * h) := by
  have hf (J : Finset ι) : (1+t) * (w J*h) ≤ Real.exp t * (poly q J * w J) +
      2 * ∑ i, q i * ((if i ∈ J then w J else 0) * h) := by
    have hh : 0 ≤ poly q J := prod_nonneg (fun i _ => by linarith [(hq i).2])
    have he := mul_le_mul_of_nonneg_right (tangent_prod hq J t) (mul_nonneg (hw J) ht)
    rw [add_mul (Real.exp t * poly q J)] at he
    refine he.trans (add_le_add ?_ ?_)
    · rw [mul_assoc (Real.exp t)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hw J) hu) hh) (Real.exp_pos _).le
    · simp only [ite_mul,zero_mul,mul_ite,mul_zero,← sum_filter,show univ.filter
        (fun i => i ∈ J) = J by ext; simp,mul_assoc,Finset.sum_mul]
      exact le_rfl
  have he := sum_le_sum (s := univ.powerset) (fun J _ => hf J)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,
    sum_comm (s := univ.powerset) (t := univ)] at he
  simpa only [Finset.sum_mul,Finset.mul_sum] using he

def moment (p : Site L → ι) (s : ℝ) (r k : ℕ) (l : ℝ) :=
  ∑ i, Dyson.Core.Symmetric.count p i * ∑ π, tilt r l π *
    ∑ σ, both s π σ * ratio (cell p i) σ ^ k

theorem transfer (hs : a ≤ s) (ha : 0 ≤ a) (hb : 0 < b)
    (hg : ∀ J π, 0 ≤ markedW p k b a s J π)
    (hδ : 0 < δ) (hq : ∀ i, q i = δ * Dyson.Core.Symmetric.count p i)
    (h0 : ∀ i, q i/b ≤ 1/2)
    (hl : 0 ≤ l) (hr : l*(C*r:ℝ) ≤ Real.log 2*(L:ℝ)^3)
    (hd : ∀ i, (cell p i).card ≤ C)
    (he : Real.exp t * ((trace (insertion p k a s q)).re / Z L s) ≤ Real.exp (-l)) :
    t * tilted L s r l ≤ 4*δ*((k:ℝ)+1) * moment p s r k l := by
  let u := fun i => q i/b
  have hu (i) : 0 ≤ u i ∧ u i ≤ 1/2 := ⟨by
    unfold u; rw [hq,Dyson.Core.Symmetric.count]; positivity,h0 i⟩
  have ht (π : Perm (Site L)) := first_tangent
    (fun J => hg J π) hu (tilt_pos r l π).le (tilt_bounds hl r π).2 t
  have h := sum_le_sum (s := univ) (fun π _ => ht π)
  simp only [marked_total,marked_first,sum_add_distrib,← Finset.mul_sum] at h
  rw [sum_comm (t := (univ : Finset ι)),marked_product _ _ hb.ne'] at h
  have hw (i : ι) := tag_upper hl hr (hd i) ((safeK_pos ha p {i}).mul
    (free_pos L (sub_nonneg.mpr hs))) (safeK_le ha hs p {i}) k
  have h1 := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hw i) (show 0 ≤ δ * Dyson.Core.Symmetric.count p i by
      unfold Dyson.Core.Symmetric.count; positivity))
  have hu' (i) (y : ℝ) : u i * (b*y) = δ * Dyson.Core.Symmetric.count p i * y := by
    rw [show u i = δ * Dyson.Core.Symmetric.count p i / b by rw [← hq],
      ← mul_assoc,div_mul_cancel₀ _ hb.ne']
  have hc := tilted_lower L (ha.trans hs) hl r
  unfold tilted at hc ⊢
  have hh (i) (w : ℝ) : δ * Dyson.Core.Symmetric.count p i * (2*((k:ℝ)+1) * w) =
      (2*δ*((k:ℝ)+1)) * (Dyson.Core.Symmetric.count p i * w) := by ring
  simp only [hh,← Finset.mul_sum] at h1
  simp only [mul_assoc,hu',← Finset.mul_sum] at h
  simp only [mul_assoc δ,← Finset.mul_sum] at h1
  unfold moment
  linarith only [h,h1,he,hc]

end Dyson.Core.Mass
