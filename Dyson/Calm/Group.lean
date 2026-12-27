module
public import Dyson.Calm.Scale

@[expose] public section
noncomputable section
namespace Dyson.Calm
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}

theorem Envelope.full (h : Envelope μ x r K) : rad (disp r x) ≤ K*√(1+duration μ r) := by
  simpa [dest] using h [] r [] (by simp)

theorem Envelope.left (h : Envelope μ x (r++w) K) : Envelope μ x r K :=
  fun a u b he => h a u (b++w) (by rw [he,List.append_assoc (a++u)])

theorem Envelope.right (h : Envelope μ x (r++w) K) : Envelope μ (dest r x) w K := by
  intro a u b he
  simpa only [dest_join,Equiv.Perm.mul_apply] using h (r++a) u b (by simp [he])

theorem Envelope.rev (h : Envelope μ x r K) : Envelope μ (dest r x) r.reverse K := by
  intro a u b he
  have hh : r = b.reverse++u.reverse++a.reverse := by simpa using congrArg List.reverse he
  have ht := h _ _ _ hh
  have hy : dest a (dest r x) = dest u.reverse (dest b.reverse x) := by
    rw [hh,dest_join,Equiv.Perm.mul_apply]
    simpa only [List.reverse_reverse,dest_join,Equiv.Perm.mul_apply] using
      dest_reverse a.reverse (dest (b.reverse++u.reverse) x)
  rw [← rad_neg,← disp_reverse u.reverse, List.reverse_reverse,duration_reverse] at ht
  rw [hy]; exact ht

theorem bound_coord (p : Cubic.Site) (j : Fin 3) : |coord j p| ≤ rad p := by
  change |(ptr p j:ℝ)| ≤ _
  fin_cases j <;> simp [ptr,rad] <;>
    linarith only [abs_nonneg (p.1:ℝ),abs_nonneg (p.2.1:ℝ),abs_nonneg (p.2.2:ℝ)]

theorem near_rad (hh : rad p₀ ≤ R) : near 0 (ptr p₀) R := by
  intro j
  have he : |(ptr p₀ j:ℝ)| ≤ (R:ℝ) := (bound_coord _ _).trans hh
  have ha : |ptr p₀ j| ≤ R := by exact_mod_cast he
  have := abs_le.mp ha; simp only [Pi.zero_apply];omega

theorem Envelope.stays (h : Envelope μ x r K) (hk : 0 ≤ K) (hr : K*√(1+duration μ r) ≤ R) :
    Channel.stays x r R := by
  rintro a b rfl
  apply near_rad;apply h.left.full.trans;apply le_trans _ hr
  rw [duration_join];have := duration_nn μ b;gcongr;linarith

structure Grouped (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (K : ℝ) : Prop where
  one : 1 ≤ K
  few : (B.card:ℝ) ≤ K
  regular : ∀ D ⊆ B, Regular μ D r K
  paths : ∀ x ∈ B, Envelope μ x r K

theorem Grouped.reg (h : Grouped μ B r K) : Regular μ B r K := h.regular _ (Subset.rfl)
theorem Grouped.nn (h : Grouped μ B r K) : 0 ≤ K := zero_le_one.trans h.one

theorem Grouped.sub (h : Grouped μ B r K) (hd : D ⊆ B) : Grouped μ D r K :=
  ⟨h.one,le_trans (by exact_mod_cast card_le_card hd) h.few, fun _ ha => h.regular _ (ha.trans hd),
    fun _ hi => h.paths _ (hd hi)⟩

theorem Grouped.left (h : Grouped μ B (r++w) K) : Grouped μ B r K :=
  ⟨h.one,h.few,fun D hd => (h.regular D hd).left,fun _ hi => (h.paths _ hi).left⟩

theorem Grouped.right (h : Grouped μ B (r++w) K) : Grouped μ (travel B r) w K := by
  refine ⟨h.one,by rw [Rotation.travel_card];exact h.few,?_,?_⟩
  · intro D hd
    have hh := (Rotation.travel_subset r.reverse).mpr hd
    rw [Rotation.travel_back] at hh
    simpa using (h.regular _ hh).right
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (h.paths j hj).right

theorem Grouped.rev (h : Grouped μ B r K) : Grouped μ (travel B r) r.reverse K := by
  refine ⟨h.one,by rw [Rotation.travel_card];exact h.few,?_,?_⟩
  · intro D hd
    have hh := (Rotation.travel_subset r.reverse).mpr hd
    rw [Rotation.travel_back] at hh
    simpa using (h.regular _ hh).rev
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (h.paths j hj).rev

theorem group (hm : Slow μ) (hw : Wide μ r) (hc : (B.card:ℝ) ≤ K)
    (hk : 1 ≤ K) (he : μ.d*Screen.hits r ≤ 1) (hs : Separated μ B r K)
    (hl : ∀ x ∈ B, Light μ x r K) (hp : ∀ x ∈ B, Envelope μ x r K) :
    Grouped μ B r (10*K^3) := by
  have ht : K ≤ 10*K^3 := by
    have hu := pow_le_pow_right₀ hk (show 1 ≤ 3 by decide);rw [pow_one] at hu;linarith
  refine ⟨hk.trans ht,hc.trans ht,fun D hd =>
    Cuts.regular hm hw (le_trans (by exact_mod_cast card_le_card hd) hc) hk he
      (fun i hi j hj => hs i (hd hi) j (hd hj)) (fun x hx => hl x (hd hx)),?_⟩
  exact fun x hx a u b ho => (hp x hx _ _ _ ho).trans
    (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _))

end Dyson.Calm
