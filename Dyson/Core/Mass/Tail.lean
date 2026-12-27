module
public import Dyson.Core.Mass.Event

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}
variable {y w v x A B ρ : ℝ}

def Lower (s : ℝ) := ∀ ε > 0, ∃ A > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ r : ℕ, 0 < r →
  massLower (side n) s ε r ≤ A*Real.exp (-c*extent (side n) r)

theorem lower (hs : 0 < s) (hm : 0 < m s) (ht : Layers.Sharp s) (hF : Boxes.Spatial s) :
    Lower s := by
  intro ε hε
  let u := min (m s/4) (ε/8)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ m s/4 := min_le_left _ _
  have he' : u ≤ ε/8 := min_le_right _ _
  have h0 : 0 < 1/2+m s-2*u := by linarith
  obtain ⟨k,w,hw,hk,hy'⟩ := select_k h0 (show 1/2+m s-2*u < 1/2+m s-u by linarith)
  let y := (1/2+m s-u)^k
  have hy : 0 < y := pow_pos (by linarith) _
  let η := w / (k+1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : k*η ≤ w := by unfold η; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  obtain ⟨A,hA,b,hb,N,hN⟩ := hF η hη
  let R := rad N
  have hR : 0 < R := by unfold R rad; positivity
  obtain ⟨z,hz,j,hj,a,ha,he,hc⟩ := small_window hs hy (capacityN R)
  obtain ⟨B,hB,c,hc',hB'⟩ := ht u hu
  let d := c/2/y
  have hd : 0 < d := by unfold d; positivity
  have hd' : d*y ≤ c/2 := (div_mul_cancel₀ _ hy.ne').le
  let κ := min (min (b/2) (d*y/4)) (Real.log 2/(capacityN R+1))
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ1 : κ ≤ b/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ d*y/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ*capacityN R ≤ Real.log 2 := by
    have hu := (le_div_iff₀ (by positivity : 0 < (capacityN R:ℝ)+1)).mp
      (show κ ≤ Real.log 2/(capacityN R+1) from min_le_right _ _)
    linarith
  refine ⟨2/w + Real.exp (κ*u/(w*u^2)),by positivity,κ*u,by positivity,?_⟩
  have hRate : 0 < markRate R a := floorRate_pos ha _
  filter_upwards [hB',absorb hB hc' hd',absorb hA hb hκ1,small_d hRate (capacityN R) d,
    side_limit.eventually (eventually_ge_atTop (R:ℝ)),side_limit.eventually
      (eventually_ge_atTop (Real.log 2/(d*y/4)))] with n hn hbn han hdN hL hx
  have hL' : R ≤ side n := by exact_mod_cast hL
  have hv := volume_pos (side n)
  let δ := d * side n / (side n:ℝ)^3
  have hp : 0 < (side n:ℝ) := by exact_mod_cast hR.trans_le hL'
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : δ * (side n:ℝ)^3 = d * side n := div_mul_cancel₀ _ hv.ne'
  intro r hr
  refine along hs hu hw h0 hk (y := y) rfl hy' hR hL' hz hj ha he hc hη hη' hδ hdN
    ?_ ?_ hκ ?_ hκ3 ?_ (by linarith) hr
  · rw [heq]
    exact (hn.trans hbn).trans_eq (by congr 1; ring)
  · rw [heq]; linarith [(div_le_iff₀ (by positivity : 0 < d*y/4)).mp hx]
  · rw [heq]; linarith [mul_le_mul_of_nonneg_right hκ2 hp.le]
  · exact (hN N le_rfl (side n) inferInstance hL' _ (rect hR hL')).trans han

def Upper (s : ℝ) := ∀ ε > 0, ∃ c > 0, ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ᶠ n in atTop,
  ∀ r ≥ r₀, massUpper (side n) s ε r ≤ Real.exp (-c*(side n:ℝ)^3)

theorem H : ∀ᶠ s : ℝ in atTop, 0 < m s ∧ Layers.Sharp s ∧ Lower s ∧ Upper s := by
  filter_upwards [eventually_gt_atTop 0,Layers.radius,Boxes.spatial_eventually] with s hs hm hf
  exact ⟨hm.1,hm.2,lower hs hm.1 hm.2 hf,fun _ => mass_upper hs.le⟩

end Dyson.Core.Mass
