module
public import Dyson.Core.Boxes.Radix
public import Dyson.Core.Boxes.Union

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ} {u : α → ℝ}
variable {k : Site L → ι} {j : Site L → κ} {g : Site L → ℝ}

structure Schedule (s η C c : ℝ) (N : ℕ) : Prop where
  pos : 0 ≤ s
  coeff : 0 < C
  tolerance : 0 < η
  rate : 0 < c
  large : 16 ≤ N
  wins : ∀ n, N ≤ n → 2 ≤ c * spanUnit n ^ 8
  F : Concentrates s C N
  fixed : ∀ L : ℕ, ∀ _ : NeZero L, N ≤ L →
    ∀ f : Site L → ℝ, (∀ x, |f x| ≤ 1) → Centered (bundle (unitLabel L)) f →
      tail s f (η/2*(L:ℝ)^3) ≤ 2*Real.exp (-(c * (L:ℝ)^3/L^2))

def fast (c : ℝ) := min c 1 / 2

theorem make (hs : 0 ≤ s) (hC : 0 < C) (hη : 0 < η) (h : Concentrates s C N) :
    ∃ c K, Schedule s η C c K := by
  obtain ⟨c,hc,K,hK,hf⟩ := h.fixed hC (show 0 < η/2 by positivity)
  have he : Tendsto spanUnit atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (he.eventually (eventually_ge_atTop (1+2/c)))
  refine ⟨c,16+K+n,hs,hC,hη,hc,by omega,?_,?_,?_⟩
  · intro j hj
    have hh := hn j (by omega)
    have hu : 1 ≤ spanUnit j := by linarith [show 0 ≤ 2/c by positivity]
    rw [mul_comm,← div_le_iff₀ hc]
    exact (show 2/c ≤ spanUnit j by linarith).trans (le_self_pow₀ hu (by decide))
  · intro L _ R hr; exact h (by omega)
  intro L _ hL f hu hc'
  exact hf (R := L) (by omega) le_rfl (unit_frame L).cells hu hc'

variable (h : Schedule s η C c N)
include h

theorem Schedule.end_step (hn : N ≤ n) (hj : Frame (rad n) j)
    (hr : rad n ≤ L) (hl : L ≤ gate n) :
    risk j s (allowance η C n) ≤ 2*Real.exp (-(fast c*L)) := by
  have he : (Fintype.card κ:ℝ) + fast c*L ≤ c*(L:ℝ)^3/L^2 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (Nat.cast_nonneg _))).trans
        (top_estimate hj hl (h.wins n hn))
  have hk : N ≤ L := hn.trans ((rad_min _).trans hr)
  have hu := union_step h.pos (unit_frame L) j he (h.fixed L _ hk)
    (show 0 + 2*(η/2) ≤ allowance η C n by linarith [allowance_min h.coeff n η])
  have hh : risk (unitLabel L) s 0 = 0 := by
    simp [risk,Dyson.Core.prob,Set.indicator,unit_variation]
  rwa [hh,zero_add] at hu

theorem Schedule.pre_step (hn : N ≤ n) (hj : Frame (rad n) j)
    (hl : gate n < L) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (k : Site L → β),
      Frame (rad (higher n)) k ∧ rad (higher n) ≤ L ∧
        risk j s (allowance η C n) ≤ risk k s (allowance η C (higher n)) +
          2*Real.exp (-(fast c*L)) := by
  have hx := h.large.trans hn
  obtain ⟨hl',hc⟩ := middle hx hl
  have hR : N ≤ rad (higher n) := hn.trans ((rad_min n).trans (rad_le n))
  have hp := rect (show 0 < rad (higher n) by unfold rad; positivity) hl'
  have hu := u_min hx
  have h2 : 1 < spanUnit n := by linarith
  have he := middle_estimate hj hx hl (show min c 1 ≤ 2 from
    (min_le_right c 1).trans (by norm_num))
  refine ⟨_,inferInstance,inferInstance,_,hp,hl',union_step h.pos hp _ he ?_
    (allowance_dec h.coeff hx η)⟩
  intro f hf hg
  have ht := h.F hR hl' hp.cells hf hg (inv_pos.mpr (zero_lt_one.trans h2))
    (inv_lt_one_of_one_lt₀ h2) hc
  rwa [div_mul_eq_mul_div]

theorem Schedule.go (hn : N ≤ n) (hj : Frame (rad n) j) (hr : rad n ≤ L) :
    risk j s (allowance η C n) ≤ ((↑(L-n):ℝ)+1)*(2*Real.exp (-(fast c*L))) := by
  induction hd : L-n using Nat.strong_induction_on generalizing n κ with
  | ind d ih =>
    by_cases hl : L ≤ gate n
    · exact (h.end_step hn hj hr hl).trans
        (le_mul_of_one_le_left (by positivity) (by simp))
    obtain ⟨β,hf,hd',k,hk,hw,he⟩ := h.pre_step hn hj (lt_of_not_ge hl)
    have hg := (higher_bounds (h.large.trans hn)).1
    have hx := (rad_min _).trans hw
    have hh := ih (L-higher n) (by omega) (hn.trans hg.le) hk hw rfl
    apply he.trans
    apply (add_le_add hh le_rfl).trans
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show L-higher n+1+1 ≤ d+1 by omega)) (by positivity)

end Dyson.Core.Boxes
