module
public import Dyson.Core.BoxFlux.Simultaneous

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open Arch Real
variable {T W : Rows L hp n} {δ : ℝ}

def spoil (m N : ℕ) (T W : Rows L hp n) : Event L (many L hp n).Ω := fun i B =>
  thin L m B ∧ active (many L hp n).trial i B ∧
    ¬(¬tooMany n (tape L hp n i) ∧
      Typical B (T i) (W i) (blockSize m) (rangeAt (blockSize m) N) p)

def risk (L d N : ℕ) (s δ : ℝ) :=
  δ+(L:ℝ)^3*safeRate N+((N:ℝ)+1)*safeRate N+(L:ℝ)^3*safeRate N+
    rush L (rangeAt d N) s+storm L (rangeAt d N) s

theorem costs {Ω : Type} [Fintype Ω] {t : Trial (Site L) Ω}
    {P Q R S U : Event L Ω} {A B C D : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hp : Bridge.prob t z P ≤ A) (hq : Bridge.prob t z Q ≤ B)
    (hr : Bridge.prob t z R ≤ C) (hs : Bridge.prob t z S ≤ D)
    (h : ∀ i B, U i B → ¬ P i B → ¬ Q i B → ¬ R i B → ¬ S i B → False) :
    Bridge.prob t z U ≤ A+B+C+D := by
  apply le_trans _ (add_le_add (add_le_add (add_le_add hp hq) hr) hs)
  unfold Bridge.prob
  rw [← assess_add,← assess_add,← assess_add]
  apply assess_mono _ _ hz
  intro i B _
  have hh := h i B
  split_ifs <;> norm_num <;> tauto

theorem fails_bound (h : Order L m k n s z hp T W) (hc : Frozen m)
    (hs : 10*rangeAt (blockSize m) N < L)
    (hr : room (blockSize m) N ≤ share N * Fintype.card (Site L))
    (hn : 0 < n) (hv : size L * (4*p) ≤ δ) (hh : 120*p ≤ 1)
    (hf : Bridge.prob (many L hp n).trial z
        (fun i B => ¬Calm (axisFlux B (tape L hp n i)) (Nat.log 2 L)
          (rangeAt (blockSize m) N)) ≤ storm L (rangeAt (blockSize m) N) s) :
    Bridge.prob (many L hp n).trial z (spoil (hp:=hp) m N T W) ≤ risk L (blockSize m) N s δ := by
  have ho := h.check N
  have h₁ := h.broad hc (by omega : 3*rangeAt (blockSize m) N < L) hr hn hv
  have h₂ := ho.crack hc.2.2
  have h₃ := burst L hp hh h.setup.total ho.field (rangeAt (blockSize m) N)
  simp only [volume,Nat.cast_pow] at h₁ h₂
  refine costs ho.field h₁ h₂ h₃ hf ?_
  rintro i B ⟨ha,hb,hm⟩ h₄ h₅ h₆ h₇
  have ht := not_or.mp (show ¬(tooMany n (tape L hp n i) ∨ _) from fun he => h₄ ⟨ha,he⟩)
  apply hm
  refine ⟨ht.1,⟨?_,not_not.mp (not_or.mp ht.2).1,?_,?_,?_⟩⟩
  · rw [← h.split];exact not_not.mp h₆
  · intro x j hj₁ hj₂
    by_contra hx
    obtain ⟨y,_,hy⟩ := Fails.signed hx ho.wide (by omega) (by omega : rangeAt (blockSize m) N ≤ j)
    exact h₅ ⟨ha,y,hy⟩
  · exact le_of_not_gt fun hgt => (not_or.mp ht.2).2 ⟨hb,hgt⟩
  rw [← h.split];exact not_not.mp h₇

end Dyson.Core.BoxFlux
