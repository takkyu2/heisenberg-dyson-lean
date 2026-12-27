module
public import Dyson.Core.Stable.Eliminate

/-! Closing an internal wire means extracting the degree-one diagonal
coefficient. The proof handles a vanishing top coefficient separately. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function

theorem upper_root (x : ℂ) : ∃ r : ℂ, 0 ≤ r.im ∧ r^2 = x := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  rcases le_total 0 r.im with h|h
  · exact ⟨r,h,hr⟩
  · exact ⟨-r,by simpa,by simpa⟩

theorem diag_deriv {a b d : ℂ} (h : ∀ v : ℂ, 0 < v.im → a+b*v+d*v^2 ≠ 0)
    (hd : d ≠ 0) {t : ℂ} (ht : 0 < t.im) : b+2*t*d ≠ 0 := by
  intro he
  obtain ⟨r,hr,hq⟩ := upper_root (-(a+b*t+d*t^2)/d)
  have hu := h (t+r) (by rw [add_im]; exact add_pos_of_pos_of_nonneg ht hr)
  rw [eq_div_iff hd] at hq
  apply hu
  linear_combination hq + r*he

variable {α : Type} [DecidableEq α] {F : Symbol α} {i j : α}

def close (F : Symbol α) (i j : α) : Symbol α :=
  fun z => F (two z i j 1 0) + F (two z i j 0 1) - 2*F (two z i j 0 0)

theorem Multi.close (h : Multi F) (i j : α) : Multi (close F i j) :=
  (((h.set j 0).set i 1).add ((h.set j 1).set i 0)).sub (((h.set j 0).set i 0).scale _)

theorem Multi.diagonal (h : Multi F) (hij : i ≠ j) (z : α → ℂ) (v : ℂ) :
    F (two z i j v v) = F (two z i j 0 0) + HalfPlane.close F i j z * v +
      HalfPlane.coeff (HalfPlane.coeff F i) j z * v^2 := by
  obtain ⟨a,b,c,d,hf⟩ := h.pair z hij
  simp only [HalfPlane.close,HalfPlane.coeff,update_comm hij.symm (f := z)]
  simp only [two] at hf ⊢
  simp only [hf,form]
  ring

variable [Fintype α]

theorem Stable.close (h : Stable F) (hij : i ≠ j) : Stable (close F i j) := by
  have hm := h.multi.close i j
  have hh := (h.coeff i).coeff j
  rcases hh.alt with hd|hd
  · let G : ℝ → Symbol α := fun t z =>
      HalfPlane.close F i j z - (t:ℂ)*I*F (two z i j 0 0)
    have hg (t : ℝ) (ht : 0 < t) : Stable (G t) := by
      have hi : 0 < (I/(t:ℂ)).im := by rw [div_im]; simp [ht]
      have he : G t = (fun z => (-(t:ℂ)*I)*F (two z i j (I/(t:ℂ)) (I/(t:ℂ)))) := by
        funext z
        rw [h.multi.diagonal hij,hd]
        simp only [G,Pi.zero_apply,zero_mul,add_zero]
        have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        field_simp
        linear_combination HalfPlane.close F i j z * Complex.I_sq
      rw [he]
      exact ((h.set j hi).set i hi).scale _
    have hc (z : α → ℂ) : ContinuousAt (fun t => G t z) 0 := by unfold G; fun_prop
    simpa [G] using Stable.right hg hc
  · have hf : Free F := by
      rcases h.alt with rfl|hf
      · exact False.elim (hd (fun _ => I) (fun _ => by simp) (by simp [HalfPlane.coeff]))
      exact hf
    let G : ℝ → Symbol α := fun t z =>
      HalfPlane.close F i j z + 2*((t:ℂ)*I)*HalfPlane.coeff (HalfPlane.coeff F i) j z
    have hg (t : ℝ) (ht : 0 < t) : Stable (G t) := by
      refine ⟨hm.add (hh.multi.scale _),Or.inr ?_⟩
      intro z hz
      apply diag_deriv (a := F (two z i j 0 0)) _ (hd z hz) (t := (t:ℂ)*I) (by simpa)
      intro v hv
      rw [← h.multi.diagonal hij]
      exact hf _ ((hz.set _ hv).set _ hv)
    have hc (z : α → ℂ) : ContinuousAt (fun t => G t z) 0 := by unfold G; fun_prop
    simpa [G] using Stable.right hg hc

end Dyson.Core.HalfPlane
