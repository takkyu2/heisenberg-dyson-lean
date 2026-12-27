module
public import Dyson.Core.Exposure.End

/-! Continuation with a moving cutoff. The family of tests may be
infinite and the finite sample spaces may differ from test to test. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Filter Topology

structure Query (α : Type) [Fintype α] [DecidableEq α] where
  sample : Type
  [space : Fintype sample]
  circuit : Trial α sample
  P : Finset α
  nonempty : P.Nonempty

attribute [instance] Query.space

variable {α : Type} [Fintype α] [DecidableEq α] {a x t c : ℝ} {Q : Set (Query α)}

def ValidAt (Q : Set (Query α)) (c a z : ℝ) :=
  ∀ q ∈ Q, c * q.P.card ≤ 1-z → q.circuit.fully z q.P ≤ a^q.P.card

theorem first_valid (ha : 0 < a) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z ∈ Set.Ico (0:ℝ) x, ValidAt Q c a z) : ValidAt Q c a x := by
  intro q hq hc
  rcases hx.1.eq_or_lt with rfl|hp
  · rw [q.circuit.fully_zero q.nonempty]; exact pow_nonneg ha.le _
  exact q.circuit.at_boundary _ hp hx.2 fun z hz =>
    h z hz q hq (hc.trans (sub_le_sub_left hz.2.le _))

theorem improved_open (ha : a ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ValidAt Q c (a/2) x) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.Icc x 1 → ValidAt Q c a y := by
  filter_upwards [Trial.uniform α hx (half_pos (pow_pos ha.1 (Fintype.card α)))] with y hy
  intro ht q hq hc
  have hu := h q hq (hc.trans (sub_le_sub_left ht.1 _))
  have hp := pow_le_pow_of_le_one ha.1.le ha.2 (card_le_univ q.P)
  have hn : (2:ℝ) ≤ 2^q.P.card :=
    le_self_pow₀ (by norm_num) (card_pos.mpr q.nonempty).ne'
  apply (hy ⟨hx.1.trans ht.1,ht.2⟩ _ _ q.circuit q.P).trans
  rw [div_pow] at hu
  have hb := hu.trans (div_le_div_of_nonneg_left (pow_nonneg ha.1.le _) (by norm_num) hn)
  linarith

theorem continuation (ha : a ∈ Set.Ioc (0:ℝ) 1) (ht : t ≤ 1)
    (improve : ∀ z ∈ Set.Icc (0:ℝ) t,
      (∀ w ∈ Set.Icc (0:ℝ) z, ValidAt Q c a w) → ValidAt Q c (a/2) z) :
    ∀ z ∈ Set.Icc (0:ℝ) t, ValidAt Q c a z := by
  intro z hz
  by_contra h
  let bad := {y | y ∈ Set.Icc (0:ℝ) t ∧ ¬ValidAt Q c a y}
  have hne : bad.Nonempty := ⟨z,hz,h⟩
  have hl : ∀ y ∈ bad, (0:ℝ) ≤ y := fun _ hy => hy.1.1
  have hb : BddBelow bad := ⟨0,hl⟩
  let x := sInf bad
  have hx : x ∈ Set.Icc (0:ℝ) t :=
    ⟨le_csInf hne hl,(csInf_le hb (show z ∈ bad from ⟨hz,h⟩)).trans hz.2⟩
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht⟩
  have hp : ∀ y ∈ Set.Ico (0:ℝ) x, ValidAt Q c a y := by
    intro y hy
    by_contra hh
    exact hy.2.not_ge (csInf_le hb (show y ∈ bad from ⟨⟨hy.1,hy.2.le.trans hx.2⟩,hh⟩))
  have hi : ValidAt Q c (a/2) x := improve _ hx fun y hy => by
    rcases hy.2.eq_or_lt with rfl|hlt
    · exact first_valid ha.1 hu hp
    · exact hp y ⟨hy.1,hlt⟩
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp (csInf_mem_closure hne hb)).and_eventually
    (improved_open ha hu hi)).exists
  exact hy.2 (he ⟨csInf_le hb hy,hy.1.2.trans ht⟩)

end Dyson.Core.Exposure
