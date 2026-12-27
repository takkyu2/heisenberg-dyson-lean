module
public import Dyson.Visit.Time
public import Dyson.Flood.Back
public import Dyson.Flood.Rate
public import Dyson.Core.Bridge.Clear
public import Dyson.Core.Pass.Nash

@[expose] public section
noncomputable section
namespace Dyson.Land
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}

attribute [local irreducible] Geometry.ball

def Clear (B : Finset (Site L)) : Prop := ∀ x, Bridge.Thin B x

theorem Clear.fence (hb : Clear B) (hl : 82 < L) (a : Point) (r : ℕ) :
    NoWall a r (holes B) 20 := by
  intro p q ha
  by_contra hn
  have hw : Wall B p q := ha.mono fun _ hi => not_not.mp hi.2
  obtain ⟨S,_,hb',hs,he,_⟩ := leaf hw hn (by omega)
  exact hb (proj L p) ⟨S,mem_powersetCard.mpr ⟨hs.trans (ball_mono _ (by decide)),he⟩,hb'⟩

theorem Clear.access (hb : Clear B) (hl : 82 < L) (a : Point) (ha : holes B a) :
    reaches (holes B) 20 a := by
  by_contra hn
  exact hb _ (short_witness hl ha hn)

theorem total_local (w : Site L → ℝ) (r : ℕ) :
    ∑ x : Site L, localSum (w ∘ proj L) r (Geometry.point x) =
    Geometry.vol r * ∑ x, w x := by
  have he (x : Site L) : localSum (w ∘ proj L) r (Geometry.point x) =
      ∑ p ∈ cube 0 r, w (x + proj L p) := by
    rw [localSum,← translate_cube,sum_image (by intro a _ b _ h;exact add_left_cancel h)]
    simp
  have ht (p : Point) : ∑ x, w (x + proj L p) = ∑ x, w x :=
    Equiv.sum_comp (Equiv.addRight (proj L p)) w
  simp_rw [he]
  rw [sum_comm]
  simp only [ht,sum_const,nsmul_eq_mul,card_real]

theorem Clear.local_nash (hb : Clear B) (hl : 82 < L) (hw : Packet B f) (a : Point)
    (hr : 20 ≤ r₀) (hh : 12*r₀ < L) (hk : k ≤ r₀) :
    localSum ((fun x => f x ^ 2) ∘ proj L) r₀ a ≤
    localSum (f ∘ proj L) r₀ a * (massCoeff / Geometry.vol k) +
    (3*(k:ℝ)*Geometry.vol 200)^2 * localSum (Geometry.density B f ∘ proj L) (20*r₀) a := by
  let w := f ∘ proj L
  let E := Geometry.density B f ∘ proj L
  have h := hb.fence hl a (20*r₀)
  have hp (i : Point) : 0 ≤ w i := hw.pos _
  have hh' (i) (hi : i ∈ cube a r₀) : mean (extend (holes B) 20 w) k i ≤
      Geometry.vol 60 / Geometry.vol k := by
    apply div_le_div_of_nonneg_right _ (Geometry.vol_pos _).le
    have he := local_mass (r := k) (k := 20) (by decide)
      (h.restrict (mem_cube.mp hi) (by omega)) hp
    exact he.trans (mul_le_of_le_one_right (Geometry.vol_pos _).le (hw.in_cube _ (by omega)))
  have hg (i) (_ : i ∈ cube a r₀) (hn : w i ≠ 0) := hb.access hl i (hw.open_at _ hn)
  have hs := smooth_holes (hole_gradient B f) hr h hk w hg
  have ht := sum_le_sum (s:=cube a r₀) fun i hi =>
    mul_le_mul_of_nonneg_left (hh' i hi) (hp i)
  rw [← sum_mul] at ht
  have hx := sq_nonneg (l2 (cube a r₀) w - 3*k*(Geometry.vol 200*work E r₀ a))
  have hn : 0 ≤ localSum E (20*r₀) a := sum_nonneg fun _ _ => density_pos _ _ _
  rw [sub_sq,l2_sq,mul_pow,mul_pow (Geometry.vol 200),show work E r₀ a ^ 2 =
    localSum E (20*r₀) a from sq_sqrt hn] at hx
  change (∑ i ∈ cube a r₀, w i^2) ≤ (∑ i ∈ cube a r₀, w i) * _ + _ * localSum E (20*r₀) a
  change (∑ i ∈ cube a r₀, w i * w i) ≤ _ + l2 (cube a r₀) w * (3*k*(Geometry.vol 200 * work E r₀ a)) at hs
  rw [massCoeff,mul_div_assoc]
  simp only [sq] at hx ⊢
  linarith only [hx,ht,hs]

def stiffnessCost := smoothCoeff * 20^3

theorem stiffnessCost_pos : 0 < stiffnessCost := mul_pos Pass.smooth_pos (by norm_num)

theorem Clear.nash (hb : Clear B) (hw : Packet B f) (hk : 0 < k)
    (hh : 12*(k+20) < L) :
    norm2 f ≤ massCoeff / (k:ℝ)^3 + stiffnessCost * k^2 * dirichlet B f := by
  have ht := sum_le_sum (s:=(univ : Finset (Site L))) fun x _ =>
    hb.local_nash (by omega) hw (Geometry.point x) (show 20 ≤ k+20 by omega) hh (by omega : k ≤ k+20)
  rw [total_local,sum_add_distrib,← sum_mul,← Finset.mul_sum,total_local,total_local,
    sum_density] at ht
  rw [norm2_eq,l2_sq]
  apply le_of_mul_le_mul_left _ (Geometry.vol_pos (k+20))
  apply ht.trans
  rw [mul_add (Geometry.vol (k+20))]
  refine add_le_add ?_ ?_
  · have hp := Pass.mass_pos
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Geometry.vol_pos _).le
    apply (mul_le_of_le_one_left (div_nonneg hp.le (Geometry.vol_pos _).le) hw.mass).trans
    exact div_le_div_of_nonneg_left hp.le (by positivity) (vol_lower _)
  have hvol : Geometry.vol (20*(k+20)) ≤ 20^3 * Geometry.vol (k+20) := by
    unfold Geometry.vol
    rw [← mul_pow]
    push_cast
    gcongr
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hvol (mul_nonneg (by norm_num) (dirichlet_pos B f))) (sq_nonneg _))
  unfold stiffnessCost smoothCoeff
  apply le_of_eq;ring

end Dyson.Land
