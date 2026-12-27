module
public import Dyson.Core.Stable.Closure

/-! Eliminate one input by specialization or coefficient extraction. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function Filter Topology

variable {α : Type} [DecidableEq α] {F : Symbol α}

def coeff (F : Symbol α) (i : α) : Symbol α :=
  fun z => F (update z i 1) - F (update z i 0)

theorem Multi.linear (h : Multi F) (z : α → ℂ) (i : α) (t : ℂ) :
    F (update z i t) = F (update z i 0) + coeff F i z * t := h.interpolate _ _ _

theorem Multi.coeff (h : Multi F) (i : α) : Multi (coeff F i) :=
  (h.set i 1).sub (h.set i 0)

variable [Fintype α]

theorem Stable.right {G : ℝ → Symbol α} (h : ∀ t : ℝ, 0 < t → Stable (G t))
    (hc : ∀ z, ContinuousAt (fun t => G t z) 0) : Stable (G 0) := by
  let H := fun t => if 0 < t then G t else 0
  have hh (t : ℝ) : Stable (H t) := by
    unfold H
    split
    next ht => exact h t ht
    exact stable_zero
  apply Stable.limit (l := 𝓝[>] (0:ℝ)) hh
  intro z
  refine Tendsto.congr' ?_ ((hc z).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [H, show (0:ℝ) < t from ht]

theorem Stable.real (h : Stable F) (i : α) (r : ℝ) :
    Stable (fun z => F (update z i r)) := by
  let G : ℝ → Symbol α := fun t z => F (update z i (r+t*I))
  have hh (t : ℝ) (ht : 0 < t) : Stable (G t) := h.set i (by simpa using ht)
  have hc (z : α → ℂ) : ContinuousAt (fun t => G t z) 0 := by
    unfold G
    simp_rw [h.multi.linear z i (r+_ * I)]
    fun_prop
  simpa [G] using Stable.right hh hc

def tilted (F : Symbol α) (i : α) (t : ℝ) : Symbol α :=
  fun z => coeff F i z - (t:ℂ)*I*F (update z i 0)

theorem Stable.coeff (h : Stable F) (i : α) : Stable (coeff F i) := by
  have hh (t : ℝ) (ht : 0 < t) : Stable (tilted F i t) := by
    have hi : 0 < (I/(t:ℂ)).im := by
      rw [div_im]; simp [ht]
    have he : tilted F i t = (fun z => (-(t:ℂ)*I)*F (update z i (I/(t:ℂ)))) := by
      funext z
      rw [tilted, h.multi.linear z i (I/(t:ℂ))]
      have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
      linear_combination (HalfPlane.coeff F i z) * Complex.I_sq
    rw [he]
    exact (h.set i hi).scale _
  have hc (z : α → ℂ) : ContinuousAt (fun t => tilted F i t z) 0 := by
    unfold tilted; fun_prop
  have he : tilted F i 0 = HalfPlane.coeff F i := by funext z; simp [tilted]
  rw [← he]; exact Stable.right hh hc

end Dyson.Core.HalfPlane
