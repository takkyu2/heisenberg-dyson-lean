module
public import Dyson.Tracks.Compare
public import Dyson.Gas.Compare
public import Dyson.Core.Ledger.Price

@[expose] public section
noncomputable section
namespace Dyson.Visit
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃ green step)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry (Near Point)
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {v p q u : Cubic.Site} {f g : Cubic.Site → ℝ}
variable {A T : Finset Cubic.Site}

theorem off (hp : p ≠ 0) (h : -p ∉ dirs) (q : Cubic.Site) :
    12*(green (p-q) - step (fun x => green (x-q)) p) = 4 * one (p=q) := by
  have ht (v : Cubic.Site) (hv : v ∈ dirs) :
      Cubic.tickets (fun x => green (x-q)) p v = 2 * green (p-q+v) := by
    have hn : p+v ≠ 0 := fun he => h ((eq_neg_of_add_eq_zero_right he) ▸ hv)
    rw [Cubic.tickets,ite_eq_right hn,show p+v-q = p-q+v by abel]
  rw [step,ite_eq_right hp,sum_congr rfl ht,← mul_sum,Cubic.sum_dirs]
  have he := Cubic.green_free (p-q)
  simp only [Cubic.free,Cubic.six,Cubic.delta,sub_eq_zero] at he
  simp only [← sub_eq_add_neg,one]
  by_cases hq : p=q <;> simp [hq] at he ⊢ <;> linarith only [he]

theorem single (q : Cubic.Site) :
    ∃ f : Cubic.Site → ℝ, Tendsto f cofinite (𝓝 0) ∧
    ∀ p, p ≠ 0 → one (p=q) ≤ 12*(f p-step f p) := by
  let F (x : Cubic.Site) := green (x-q)
  let G (x : Cubic.Site) := 1-12*(F (-x)-step F (-x))
  obtain ⟨b,hb⟩ := (dirs.finite_toSet.image G).bddAbove
  refine ⟨fun p => F p + (3*b/2)*green p,?_,?_⟩
  · have hF : Tendsto F cofinite (𝓝 0) := Cubic.green_decay.comp (Cubic.shift_sub q)
    simpa using hF.add (Cubic.green_decay.const_mul (3*b/2))
  intro p hp
  rw [Cubic.step_add,Cubic.step_scale]
  have he := congrArg ((3*b/2) * ·) (Collision.green_at hp)
  by_cases h : -p ∈ dirs
  · have hh : G (-p) ≤ b := hb ⟨-p,h,rfl⟩
    rw [ite_eq_left h] at he
    simp only [G,neg_neg] at hh
    linarith only [hh,he,one_le (p=q)]
  rw [ite_eq_right h] at he
  have hh : 12*(F p-step F p) = 4 * one (p=q) := off hp h q
  linarith only [hh,he,one_nn (p=q)]

theorem multiple (A : Finset Cubic.Site) :
    ∃ f : Cubic.Site → ℝ, Tendsto f cofinite (𝓝 0) ∧
    ∀ p, p ≠ 0 → one (p ∈ A) ≤ 12*(f p-step f p) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,tendsto_const_nhds,fun p _ => ?_⟩
    simp [one,Cubic.step_const]
  | @insert q A _ ih =>
    obtain ⟨f,hf,h⟩ := ih
    obtain ⟨g,hg,k⟩ := single q
    refine ⟨fun x => f x + g x,by simpa using hf.add hg,fun p hp => ?_⟩
    rw [Cubic.step_add]
    have ht : one (p ∈ insert q A) ≤ one (p ∈ A)+one (p=q) := by
      by_cases he : p=q
      · simp [one,he]; split <;> norm_num
      by_cases hp : p ∈ A <;> simp [one,he,hp]
    linarith only [ht,h p hp,k p hp]

theorem super_pos (hf : Tendsto f cofinite (𝓝 0))
    (h : ∀ p, p ≠ 0 → one (p ∈ A) ≤ 12*(f p-step f p)) (hp : p ≠ 0) : 0 ≤ f p := by
  have hd : Tendsto (fun x => -1*f x) cofinite (𝓝 0) := by simpa using hf.const_mul (-1)
  suffices -1 * f p ≤ 0 by linarith
  apply Cubic.maximum hd _ p hp
  intro q hq
  rw [Cubic.step_scale]
  linarith only [h q hq,one_nn (q ∈ A)]

structure Compact (A : Finset Cubic.Site) (C ε : ℝ) (f : Cubic.Site → ℝ) : Prop where
  small : ∀ p, 0 ≤ f p ∧ f p ≤ C
  support : {p | f p ≠ 0}.Finite
  source : ∀ p, p ≠ 0 → one (p ∈ A) - ε ≤ 12*(f p-step f p)

theorem compact (A : Finset Cubic.Site) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ f, Compact A C ε f := by
  obtain ⟨f,hf,h⟩ := multiple A
  have hB := eventually_cofinite.mp (hf.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨b,hb⟩ := (hB.image f).bddAbove
  refine ⟨max 1 b, le_max_left _ _,fun ε he =>
    ⟨fun p => max 0 (f p-ε/12),fun p => ⟨le_max_left _ _,?_⟩,?_,?_⟩⟩
  · have hp : f p ≤ max 1 b := by
      by_cases ht : f p < 1
      · exact ht.le.trans (le_max_left _ _)
      exact le_max_of_le_right (hb ⟨p,ht,rfl⟩)
    exact max_le (le_max_of_le_left zero_le_one) (by linarith only [hp,he])
  · apply (eventually_cofinite.mp (hf.eventually (gt_mem_nhds (by positivity : 0 < ε/12)))).subset
    intro p hp hh
    exact hp (max_eq_left (sub_nonpos.mpr (le_of_lt hh)))
  · intro p hp
    have ht := Cubic.step_mono (f:=fun x => max 0 (f x-ε/12)) (g:=f) hp
      (fun q hq => max_le (super_pos hf h hq) (by linarith only [he]))
    linarith only [ht,h p hp,le_max_right (0:ℝ) (f p-ε/12)]

end Dyson.Visit
