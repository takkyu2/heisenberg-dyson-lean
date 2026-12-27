module
public import Dyson.Information.Location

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

structure Observable (C : ℝ) (f : Family L) : Prop where
  size : ∀ i r, |f i r| ≤ C
  tracks : ∀ i B, i ∈ B → ∀ r, f i (record B r) = f i r

variable {f y₀ : Family L}

theorem Observable.read (hf : Observable 1 f) (i : Site L) : Reads i (f i) :=
  ⟨hf.size i,hf.tracks i⟩

theorem Observable.neg (hf : Observable C f) : Observable C (fun i r => -f i r) :=
  ⟨fun i r => by rw [abs_neg]; exact hf.size i r,
    fun i B hi r => congrArg Neg.neg (hf.tracks i B hi r)⟩

theorem Observable.mix (hf : Observable 1 f) :
    Observable 1 (fun i r => (1-f i r)/2) := by
  refine ⟨fun i r => ?_,fun i B hi r => by rw [hf.tracks i B hi r]⟩
  have ha := abs_le.mp (hf.size i r)
  rw [abs_le];constructor <;> linarith

theorem Observable.product (hf : Observable 1 f) (hy : Observable C y₀) :
    Observable C (fun i r => y₀ i r*f i r) := by
  refine ⟨fun i r => ?_,fun i B hi r => by rw [hf.tracks i B hi r,hy.tracks i B hi r]⟩
  rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (hf.size i r)).trans (hy.size i r)

def expense (g : Grid L s) (hh : 0 ≤ h) (t : ℝ) :=
  (4*t^2 + 2*load g.p (g.n+g.n) hh + (↑(g.n+g.n):ℝ)*(err L*g.p.d^2)) / t

theorem uniform (g : Grid L s) (hh : 0 ≤ h) (ht : t ∈ Set.Ioc (0:ℝ) (1/2))
    (hf : Observable 1 f) :
    |sample g hh (half g f) - prior g (plain f)| ≤ expense g hh t := by
  rw [sample_eq,← half_free,expense,le_div_iff₀ ht.1,mul_comm]
  refine legs _ _ _ ?_ (fun i r => hf.size ..) ⟨ht.1.le,ht.2⟩
  intro i r
  simp only [record_take,Equiv.Perm.one_apply]
  exact hf.tracks _ _ (mem_singleton_self _) _

theorem scaled (g : Grid L s) (hh : 0 ≤ h) (ht : t ∈ Set.Ioc (0:ℝ) (1/2))
    (hc : 0 < C) (hf : Observable C f) :
    |sample g hh (half g f) - prior g (plain f)| ≤ C*expense g hh t := by
  have hh' : Observable 1 (fun i r => f i r/C) := by
    refine ⟨fun i r => ?_,fun i B hi r => by rw [hf.tracks i B hi r]⟩
    rw [abs_div,abs_of_pos hc];exact div_le_one_of_le₀ (hf.size ..) hc.le
  have he := uniform g hh ht hh'
  unfold half plain at *
  rw [Avg.div,Avg.div,← sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm] at he
  exact he

def Matches (g : Grid L s) (hh : 0 ≤ h) (ε : ℝ) :=
  ∀ f : Family L, Observable 1 f →
    |sample g hh (fun a => mark a*half g f a) -
      2*sample g hh (fun a => pay g (exp (-h)) a*half g f a)| ≤ ε

theorem matches_limit (L : ℕ) [NeZero L] (s : ℝ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ g in fine L s, Matches g hh.le ε := by
  obtain ⟨C,_,hC⟩ := D5 L s hh
  have hl : Tendsto (fun g : Grid L s => C*g.p.d) (fine L s) (𝓝 0) := by
    simpa using (Grid.vanishes L s).const_mul C
  filter_upwards [hl.eventually_le_const he] with g hg
  intro f hf
  rw [open_sample,open_sample,← Avg.scale,← Avg.sub]
  apply le_trans (Avg.abs_le ..)
  exact (Avg.le _ fun i => hC g i (f i) (hf.read _)).trans hg

end Dyson.Information
