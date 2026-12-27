module
public import Dyson.Information.Uniform

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

variable {f y₀ : Family L} {g : Grid L s} {hh : 0 ≤ h}

def shortfall (g : Grid L s) (hh : 0 ≤ h) (Y : Family L) :=
  sample g hh (fun a => max (half g Y a - pay g (exp (-h)) a) 0)

def loss (g : Grid L s) (hh : 0 ≤ h) (Y : Family L) (C t ε : ℝ) :=
  load g.p (g.n+g.n) hh - 2*prior g (plain Y) +
    4*shortfall g hh Y + 4*C*expense g hh t + 2*ε

theorem lower (hm : Matches g hh ε) (ht : t ∈ Set.Ioc (0:ℝ) (1/2))
    (hc : 0 < C) (hy : Observable C y₀) (hf : Observable 1 f) (hn : ∀ i r, 0 ≤ f i r) :
    2*prior g (fun a => plain y₀ a * plain f a) ≤
      sample g hh (fun a => mark a * half g f a) + 2*shortfall g hh y₀ +
        2*C*expense g hh t + ε := by
  have he := (abs_le.mp (hm _ hf)).1
  have hv := (abs_le.mp (scaled g hh ht hc (hf.product hy))).1
  have h₁ : sample g hh (fun a => half g y₀ a*half g f a) ≤
      sample g hh (fun a => pay g (exp (-h)) a * half g f a) + shortfall g hh y₀ := by
    rw [shortfall,← Avg.add]
    apply Avg.mono
    intro a
    have hh₁ : half g f a ≤ 1 := (abs_le.mp (hf.size ..)).2
    have hh₀ : 0 ≤ half g f a := hn ..
    rw [← sub_le_iff_le_add',← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hh₀).trans
      (mul_le_of_le_one_right (le_max_right _ _) hh₁)
  unfold half plain at *
  linarith only [he,hv,h₁]

theorem signed (hm : Matches g hh ε) (ht : t ∈ Set.Ioc (0:ℝ) (1/2))
    (hc : 0 < C) (hy : Observable C y₀) (hf : Observable 1 f) :
    sample g hh (fun a => mark a * half g f a) - 2*prior g (fun a => plain y₀ a * plain f a) ≤
      loss g hh y₀ C t ε := by
  have he := lower hm ht hc hy hf.mix (fun i r =>
    div_nonneg (sub_nonneg.mpr (abs_le.mp (hf.size i r)).2) (by norm_num))
  simp only [half,plain,← mul_div_assoc,mul_sub,mul_one,Avg.div,Avg.sub,load_eq] at he
  unfold loss half plain
  linarith

theorem D13_reduce (hm : Matches g hh ε) (ht : t ∈ Set.Ioc (0:ℝ) (1/2))
    (hc : 0 < C) (hy : Observable C y₀) (hf : Observable 1 f) :
    |sample g hh (fun a => mark a * half g f a) - 2*prior g (fun a => plain y₀ a * plain f a)| ≤
      loss g hh y₀ C t ε := by
  refine abs_le.mpr ⟨?_, signed hm ht hc hy hf⟩
  have ht' := signed hm ht hc hy hf.neg
  simp only [half,plain,mul_neg,Avg.neg] at ht' ⊢
  linarith only [ht']

end Dyson.Information
