module
public import Dyson.Core.Geometry.Leakage
public import Dyson.Core.Geometry.TorusEnergy

/-! Fixed-source estimates with leakage and failure charged at their
actual mass or probability, respectively. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real
open scoped Classical
attribute [local irreducible] ball

structure Window (L r n : ℕ) : Prop where
  large : 200 ≤ r
  small : 40*r < L
  levels : 1 ≤ n
  cover : L ≤ radius r n
  bound : radius r n ≤ 2*L

variable {L r k m n : ℕ}

theorem window_exists (hr : 200 ≤ r) (hl : 40*r < L) : ∃ n, Window L r n := by
  have hh : ∃ j, L ≤ radius r j := by
    refine ⟨L,Nat.lt_two_pow_self.le.trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (by omega)
  let n := Nat.find hh
  have he : L ≤ radius r n := Nat.find_spec hh
  have hp : 1 ≤ n := by
    by_contra! hn
    rw [show n = 0 by omega,radius_zero] at he; omega
  refine ⟨n,hr,hl,hp,he,?_⟩
  have ht : radius r (n-1) < L :=
    lt_of_not_ge (Nat.find_min hh (show n-1 < n by omega))
  have hu := radius_succ r (n-1)
  rw [Nat.sub_add_cancel hp] at hu; omega

theorem Window.width (h : Window L r n) : 3 * Geometry.width n < L := by
  have ht : 10*Geometry.width n ≤ radius r n := by
    rw [Geometry.width,← mul_assoc,radius]
    exact Nat.mul_le_mul h.large (pow_le_pow_right₀ (by decide) (by omega))
  have := h.bound; have := width_pos n; omega

theorem Window.enough (h : Window L r n) : 82 < L := by
  have := h.large; have := h.small; omega

variable [NeZero L] {B : Finset (Site L)} {x : Site L} {w f : Site L → ℝ}

def bad (B : Finset (Site L)) (x : Site L) (r n : ℕ) : ℝ :=
  if Good (point x) r n B then 0 else 1

theorem bad_pos (B : Finset (Site L)) (x : Site L) (r n : ℕ) : 0 ≤ bad B x r n := by
  unfold bad; split <;> norm_num

theorem local_work (h : Window L r n) (B : Finset (Site L)) (f : Site L → ℝ) (c : Point) :
    work (density B f ∘ proj L) r c ≤ √(2 * dirichlet B f) := by
  rw [← sum_density]
  exact sqrt_le_sqrt (injective_sum (by have := h.small; omega : 2*(20*r) < L)
    (density_pos B f) c)

theorem Packet.once (hw : Packet B w) (h : Window L r n) (x : Site L)
    (hf : ∀ i, f i ≤ 1) :
    w ⬝ᵥ f ≤ paired (point x) r (w ∘ proj L) (f ∘ proj L) + leak w x r := by
  simpa only [proj_point] using split_pair hw hf (show 2*r < L by have := h.small; omega) (point x)

theorem Packet.nash (hw : Packet B w) (h : Window L r n) (x : Site L) (hk : k ≤ r) :
    l2 univ w ^ 2 ≤ vol 60 / vol k +
      l2 univ w * (3*k*(vol 200 * √(2*dirichlet B w))) + leak w x r + bad B x r n := by
  have ht := h.small
  have hn := l2_pos univ w
  have hv := vol_pos 200
  have hp := hw.leak_pos x r
  have hh := div_nonneg (vol_pos 60).le (vol_pos k).le
  unfold bad; split
  next he =>
    rw [add_zero]
    have hg := localized_nash (hole_gradient B w) (by have := h.large; omega : 20 ≤ r)
      he.2.1.start hk (fun _ => hw.pos _) (hw.in_cube _ (by omega)) (hw.access he.1)
    have he' : l2 univ w ^ 2 = w ⬝ᵥ w := by rw [l2_sq]; simp [dotProduct,sq]
    rw [he']
    apply (hw.once h x hw.le_one).trans
    apply add_le_add_left
    have hq : paired (point x) r (w ∘ proj L) (w ∘ proj L) =
        l2 (cube (point x) r) (w ∘ proj L) ^ 2 := by rw [l2_sq]; simp [sq,paired]
    rw [hq]
    apply hg.trans
    have hf := local_norm w (point x) (show 2*r < L by omega)
    have hc := local_work h B w (point x)
    have hu := work_nonneg (density B w ∘ proj L) r (point x)
    gcongr
  next =>
    have he : l2 univ w ^ 2 ≤ 1 := by nlinarith [hw.norm]
    exact he.trans (le_add_of_nonneg_left (by positivity))

theorem Packet.mixed (hw : Packet B w) (h : Window L r n) (x : Site L)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hk : 0 < k) (he : radius k m = r) {u : ℝ} (hu : 0 ≤ u) :
    w ⬝ᵥ f ≤ 2 * (∑ i, f i) / Fintype.card (Site L) +
      budget (density B f ∘ proj L) (point x) r n +
      costAt k u * work (density B f ∘ proj L) r (point x) + leak w x r + bad B x r n +
        (if l2 univ w ≤ u then 0 else 1) := by
  have ht := h.small
  have hv := vol_pos 200
  have hp := hw.leak_pos x r
  have hh := sum_nonneg (s := univ) (fun i _ => hf i)
  have hb := budget_nonneg (density B f ∘ proj L) (point x) r n
  have hc := work_nonneg (density B f ∘ proj L) r (point x)
  have ha : 0 ≤ costAt k u := by unfold costAt; positivity
  have ht' : w ⬝ᵥ f ≤ 1 :=
    (sum_le_sum (s := univ) (fun i _ => mul_le_of_le_one_right (hw.pos i) (hf' i))).trans hw.mass
  unfold bad
  split
  next hg =>
    split
    next hw' =>
      rw [add_zero,add_zero]
      have hl := weighted_mean (hole_gradient B f) (fun _ => hf _)
        (show 20 ≤ r by have := h.large; omega) hk he hg.2.1 h.levels
        (sample_subset h.cover) (hg.2.2.enough h.bound) sample_reaches
        (fun _ => hw.pos _) (hw.in_cube _ (by omega)) (hw.access hg.1)
      apply (hw.once h x hf').trans
      apply add_le_add_left
      apply hl.trans
      refine add_le_add (add_le_add_left (hg.2.2.cost hf) _) ?_
      have hu' := (local_norm w (point x) (by omega : 2*r < L)).trans hw'
      unfold innerCost costAt
      gcongr
      exact hu'
    next => exact ht'.trans (le_add_of_nonneg_left (by positivity))
  next =>
    have hn : (0:ℝ) ≤ if l2 univ w ≤ u then 0 else 1 := by split <;> norm_num
    exact ht'.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hn))

end Dyson.Core.Geometry
