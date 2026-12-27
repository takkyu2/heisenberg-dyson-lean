module
public import Dyson.Core.Layers.Fit
public import Dyson.Core.Replicas.Rare

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate
open scoped Matrix.Norms.Operator

theorem exclude (hs : 0 < s) (hm : 0 < m s) (hc : Uniform s) (hsp : Boxes.Spatial s)
    (hd : 0 < d) :
    ∃ a > 0, ∀ᶠ k in atTop, ∀ r, rad (even k) r ≤ m s-d →
      top (even k) s r < Real.exp (-a*side k) := by
  let y := m s/2
  have hy : 0 < y := half_pos hm
  have hy' : y ≤ 1 := by unfold y; linarith [(m_range hs.le).2]
  have hf : ‖(y:ℂ)-2‖ = 2-y := by
    rw [show (y:ℂ)-2 = ((y-2:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  let b := d*m s/4
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨R,hr,hR,ε,hε,he,hb',hu⟩ := Rigidity.obstruction
    (show 1 ≤ ‖(y:ℂ)-2‖ by linarith) (by linarith) hb
  obtain ⟨B,W,iB,iW,η,hη,hk,h₁,h₂,h₃,h₄⟩ := widths hs.le hsp hε
  obtain ⟨ι,iι,p,hp⟩ := F4 B W
  have hg : ∀ᶠ t : ℝ in 𝓝[>] 0, t*loadFactor B ≤ s :=
    nhdsWithin_le_nhds (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const _).eventually_le_const
      (by simpa using hs))
  obtain ⟨t,ht₁,ht₂,ht₃,(ht : 0 < t)⟩ := ((upper hs.le hε B W).and
    ((F6 hs.le hc p hε he B W).and (hg.and eventually_mem_nhdsWithin))).exists
  obtain ⟨a,ha,hv⟩ := rare hs.le hε hη ht hd hk h₃ h₄
  refine ⟨a,ha,?_⟩
  filter_upwards [ht₁,ht₂,(vol_limit.const_mul_atTop ht).eventually hu,hv,
    F5 hs.le hε hη ht h₁ h₂ hk p] with k hl hx hw hq ht'
  intro r hrad
  by_contra! hu'
  have htop := hq r hrad hu'
  have hV := mul_pos ht (vol_pos (even k))
  have hgain : b*(t*vol (even k)) ≤ one (even k) B W s t y - t*vol (even k)*line s y := by
    have hh : b ≤ d*m s/2-4*ε := by unfold b at *; linarith
    unfold y
    linarith only [htop,mul_le_mul_of_nonneg_left hh hV.le]
  have ha' : 0 ≤ one (even k) B W s t y := by
    have hl' := (line_bounds hs.le hy.le (show y ≤ 4 by linarith)).1
    linarith only [mul_nonneg hV.le hl',mul_pos hb hV,hgain]
  exact decisive _ hs.le ht (sub_nonneg.mpr ht₃) hε he hy.le hy' hr hR hp hx hl hw.1
    (ht' y) ha' (hw.2 _ hgain)

end Dyson.Core.Layers
