module
public import Dyson.Entry.Known
public import Dyson.Entry.Minor

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def Moves (μ : Mesh L) (n : ℕ) (C K : ℝ) :=
  ∀ B (f : Story L → Aug (Site L) → ℝ), (∀ r, Regular (C+4) (f r)) →
    |μ.run n (fun r => f (record B r) (raw (roll r) B)) -
      μ.run n (fun r => f (record B r) (sheet μ B r))| ≤ K*μ.d

def actual (B : Finset (Site L)) (r w : Story L) := kernel (raw (roll (r++w)) B)
def middle (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :=
  kernel (raw (roll r) B)*finish μ B r w

def pairMean (μ : Mesh L) (n : ℕ) (f : Pair L) := μ.run n (fun r => μ.run n (f r))
variable {W : M (Site L)} {f : Pair L}

theorem Moves.last (hm : Moves μ n C K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hw : Within 1 W) (hf : Known B x C f) :
    |pairMean μ n (fun r w => f r w*minor z W (actual B r w)) -
      pairMean μ n (fun r w => f r w*minor z W (middle μ B r w))| ≤ K*μ.d := by
  unfold pairMean
  apply (Avg.difference ..).trans
  apply Avg.le
  intro r
  have hh := hm (travel B r) (fun w X => f r w*minor z W (kernel (raw (roll r) B)*kernel X))
    (fun w => last_minor hz (hf.bound r w) hw (raw_sub ..))
  simp only [hf.last] at hh
  simp only [actual,middle,roll_join,raw_splice,splice_kernel];exact hh

theorem Moves.first (hm : Moves μ n C K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hw : Within 1 W) (hf : Known B x C f) :
    |pairMean μ n (fun r w => f r w*minor z W (middle μ B r w)) -
      pairMean μ n (fun r w => f r w*minor z W (roundTrip μ B x r w))| ≤ K*μ.d := by
  unfold pairMean
  rw [Mesh.commute,Mesh.commute (F:=fun r w => f r w * minor z W (roundTrip μ B x r w))]
  apply (Avg.difference ..).trans
  apply Avg.le
  intro w
  have hh := hm (insert x B) (fun r X => f r w *
    minor z W ((patch B x (dest r x) + kernel X)*finish μ B r w))
    (fun r => first_minor hz (hf.bound r w) hw (patch_sub ..) (finish_sub ..))
  simpa only [hf.first,finish_first,recorded _ (mem_insert_self x B),patch_raw,
    middle,roundTrip,start] using hh

theorem Moves.both (hm : Moves μ n C K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hw : Within 1 W) (hf : Known B x C f) :
    |pairMean μ n (fun r w => f r w*minor z W (actual B r w)) -
      pairMean μ n (fun r w => f r w*minor z W (roundTrip μ B x r w))| ≤ 2*K*μ.d := by
  rw [two_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hm.last hz hw hf) (hm.first hz hw hf))

theorem moves_uniform (L : ℕ) [NeZero L] (s C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Grid L s, Moves g.p g.n C K := by
  obtain ⟨k,hk,h⟩ := regular_bound L (C+4) (s/2)
  exact ⟨k,hk,fun g => h _ _ g.dur⟩

end Dyson.Entry
