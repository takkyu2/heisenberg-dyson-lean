module
public import Dyson.Core.Stable.Multi

/-! A pointwise closure theorem for multiaffine stability.
No complex-analytic normal-family or root-continuity theorem is needed. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function Filter Topology

theorem affine_bound {a b x : ℂ} (h : ∀ t : ℂ, 0 < t.im → a+b*t ≠ 0)
    (hx : 0 < x.im) (y : ℂ) :
    ‖a+b*y‖ ≤ ‖a+b*x‖*(1 + ‖y-x‖/x.im) := by
  have he : ‖b‖ * x.im ≤ ‖a+b*x‖ := by
    by_cases hb : b = 0
    · simp [hb]
    calc
      _ ≤ ‖b‖ * ‖a/b+x‖ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (slope h)).trans (by simpa only [add_im] using im_le_norm (a/b+x))) (norm_nonneg _)
      _ = _ := by rw [← norm_mul,mul_add,mul_div_cancel₀ _ hb]
  rw [show a+b*y = (a+b*x)+b*(y-x) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,mul_add,mul_one,mul_div_assoc',add_le_add_iff_left,le_div_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (y-x))]

variable {α : Type} [DecidableEq α] {F : Symbol α}

theorem Stable.bound (h : Stable F) {z : α → ℂ} (hz : Upper z) (i : α) (t : ℂ) :
    ‖F (update z i t)‖ ≤ ‖F z‖ * (1+‖t-z i‖/(z i).im) := by
  rcases h.alt with rfl|hf
  · simp
  obtain ⟨a,b,ha⟩ := h.multi z i
  have he (v : ℂ) (hv : 0 < v.im) : a + b*v ≠ 0 := by
    rw [← ha]; exact hf _ (hz.set _ hv)
  have hb := ha (z i)
  rw [update_eq_self] at hb
  rw [ha,hb]
  exact affine_bound he (hz i) t

variable {γ : Type} {l : Filter γ} [l.NeBot] {G : γ → Symbol α}

theorem Multi.limit (h : ∀ n, Multi (G n))
    (ht : ∀ z, Tendsto (fun n => G n z) l (𝓝 (F z))) : Multi F := by
  intro z i
  refine ⟨F (update z i 0), F (update z i 1)-F (update z i 0),?_⟩
  intro t
  have hh := (ht (update z i 0)).add
    (((ht (update z i 1)).sub (ht (update z i 0))).mul_const t)
  refine tendsto_nhds_unique (ht _) ?_
  exact hh.congr fun n => ((h n).interpolate z i t).symm

theorem propagate_zero (h : ∀ n, Stable (G n))
    (ht : ∀ z, Tendsto (fun n => G n z) l (𝓝 (F z)))
    {z : α → ℂ} (hz : Upper z) (he : F z = 0) (i : α) (t : ℂ) :
    F (update z i t) = 0 := by
  have hb := le_of_tendsto_of_tendsto ((ht (update z i t)).norm)
    ((ht z).norm.mul_const (1+‖t-z i‖/(z i).im)) (Eventually.of_forall fun n => (h n).bound hz i t)
  simpa [he] using hb

variable [Fintype α]

theorem Multi.upper_zero (h : Multi F) (he : ∀ z, Upper z → F z = 0) : F = 0 := by
  have hb (s : Finset α) : ∀ z, (∀ i ∉ s, 0 < (z i).im) → F z = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun z hz => he z (fun i => hz i (Finset.notMem_empty _))
    | @insert i s hi ih =>
      intro z hz
      obtain ⟨a,b,ha⟩ := h z i
      have hh (t : ℂ) (ht : 0 < t.im) : a+b*t = 0 := by
        rw [← ha]
        refine ih _ ?_
        intro k hk
        by_cases hki : k = i
        · subst k; rwa [update_self]
        · rw [update_of_ne hki]; exact hz k (by simp [hk,hki])
      have h1 := hh I (by simp)
      have h2 := hh (I+1) (by simp)
      have hb : b = 0 := by linear_combination h2 - h1
      have ha0 : a = 0 := by simpa [hb] using h1
      simpa [ha0,hb] using ha (z i)
  exact funext fun z => hb Finset.univ z (by simp)

theorem Stable.limit (h : ∀ n, Stable (G n))
    (ht : ∀ z, Tendsto (fun n => G n z) l (𝓝 (F z))) : Stable F := by
  have hm := Multi.limit (fun n => (h n).multi) ht
  refine ⟨hm,or_iff_not_imp_left.mpr ?_⟩
  intro hF z hz he
  apply hF
  apply hm.upper_zero
  intro w hw
  have hb (s : Finset α) : F (fun i => if i ∈ s then w i else z i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using he
    | @insert i s hi ih =>
      have hu : Upper (fun k => if k ∈ s then w k else z k) := by
        intro k; dsimp only; split
        · exact hw _
        · exact hz _
      have hf : (fun k => if k ∈ insert i s then w k else z k) =
          update (fun k => if k ∈ s then w k else z k) i (w i) := by
        funext k; by_cases hk : k = i <;> simp [hk]
      rw [hf]
      exact propagate_zero h ht hu ih _ _
  simpa using hb Finset.univ

end Dyson.Core.HalfPlane
