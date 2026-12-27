module
public import Dyson.Core.FieldLaw.Sandwich

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

open Real

structure Ordered (s : ℝ) : Prop where
  warm : 0 < s
  ferro : 0 < m s
  sharp : Layers.Sharp s
  lower : Mass.Lower s
  upper : Mass.Upper s

theorem late : ∀ᶠ s : ℝ in atTop, Ordered s := by
  filter_upwards [Mass.H,eventually_gt_atTop 0] with s h hs
  exact ⟨hs,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def scaleTail (L : ℕ) (h b : ℝ) := exp (-(b*h*(L:ℝ)^3))

theorem tail_zero (hh : 0 < h) (hb : 0 < b) :
    Tendsto (fun n => scaleTail (side n) h b) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp side_limit
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (ht.const_mul_atTop (mul_pos hb hh)))

def Transfers (s b h : ℝ) :=
  ∀ A > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) h, ∀ k : ℕ, 0 < k →
    ∀ F : Room (side n) k → ℝ, (∀ u, F u ∈ Set.Icc (0:ℝ) 1) →
      clock s h F ≤ A * scaleTail (side n) h b → clock s t F < ε

theorem Ordered.transfer (H : Ordered s) (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Set.Ioc (0:ℝ) 1 ∧ Transfers s b h := by
  have hd : 0 < b/4 := by positivity
  obtain ⟨c,hc,hl⟩ := below H.warm.le H.ferro H.sharp hd
  filter_upwards [above H.warm.le hd] with h hh
  refine ⟨hh.1,?_⟩
  have hh' := hh.1.1
  have ht := (tendsto_const_nhds (x:=log 2)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const
    (show 0 < h*(b/4)/2 by positivity))).exists
  intro A hA ε he
  let δ := ε/(3*exp c)
  have hp : 0 < δ := by unfold δ; positivity
  have hz := (tail_zero hh' (show 0 < b/2 by positivity)).const_mul (2*A)
  rw [mul_zero] at hz
  filter_upwards [hl,hh.2,mass_small H.lower hd hr hp,hz.eventually (gt_mem_nhds hp)]
    with n hn hu hm ha
  intro t ht k hk F hf hb'
  have : NeZero k := ⟨hk.ne'⟩
  have hy := bridge H.warm.le ht.1 ht.2 (hn t ht.1) hu hr hr' hf
  have hx : 2*fee (side n) h (b/4) * clock s h F < δ := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' (by unfold fee;positivity))
    apply lt_of_eq_of_lt _ ha
    unfold fee scaleTail
    rw [show ∀ x y : ℝ, 2*x*(A*y)=2*A*(x*y) by intros;ring,← exp_add]
    congr 2;ring
  have heq : exp c * (3*δ) = ε := by unfold δ;field_simp
  exact hy.trans_lt ((mul_lt_mul_of_pos_left (show Mass.massLower (side n) s (b/4) r +
    2*fee (side n) h (b/4) * clock s h F < 3*δ by linarith) (exp_pos _)).trans_eq heq)

end Dyson.Core.FieldLaw
