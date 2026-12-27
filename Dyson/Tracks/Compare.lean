module
public import Dyson.Tracks.Pay

@[expose] public section
noncomputable section
namespace Dyson.Tracks
open Finset Filter Topology Dyson.Core Dyson.Core.Pointed Dyson.Gas Dyson.Screen Matrix
open Dyson.Core.Quantum Dyson.Core.FreeEnergy.Reflect
open Dyson.Puncture
open scoped Matrix.Norms.Operator
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {A U : Op (Site L)} {z : ℝ}

def defect (L : ℕ) [NeZero L] (h t : ℝ) :=
  value h (1:Op (Site L))*(t*Fintype.card (Edge L))

theorem defect_pos (L : ℕ) [NeZero L] (h : ℝ) (ht : 0 ≤ t) : 0 ≤ defect L h t :=
  mul_nonneg (value_empty ..) (by positivity)

theorem Safe.bound (hu : Safe μ (4*n) h) (hn : 0 < n) (hb : B.card ≤ 2)
    (hF : ∀ r : Story L, r.length = 4*n → F r ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ r : Story L, r.length = 4*n → F (record B r) = F r) :
    paintLaw μ (4*n) h F ≤ fee * μ.run (4*n) F + defect L h μ.d := by
  have heq := joint μ (4*n) hb h F
  have ht : μ.run (4*n) (fun r => Screen.density h r * F r) =
      μ.run (4*n) (fun r => value h (stack μ B (record B r)).prod * F r) := by
    refine Eq.trans ?_ (heq.trans ?_)
    · exact same _ _ fun r hr => by rw [he r hr]
    · exact same _ _ fun r hr => by rw [he r hr]
  let X := value h (1:Op (Site L))/(↑(4*n:ℕ):ℝ)
  have hx : 0 ≤ X := div_nonneg (value_empty ..) (by positivity)
  have ha := μ.compare (4*n) (F := fun r => value h (stack μ B (record B r)).prod * F r)
    (G := fun r => fee*Screen.total μ (4*n) h * F r + X*Screen.hits r) fun r hr => by
      refine (mul_le_mul_of_nonneg_right (hu.stack_le hn hb hr) (hF r hr).1).trans ?_
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg hx (hits_nn _)) (hF r hr).2)
  rw [Avg.add,Avg.scale,Avg.scale,mean_hits,← ht] at ha
  have hm : X*(↑(4*n:ℕ)*(μ.d*Fintype.card (Edge L))) = defect L h μ.d := by
    unfold X defect
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [hm] at ha
  apply (div_le_iff₀ (total_pos μ (4*n) h)).mpr
  rw [add_mul,mul_right_comm fee]
  exact ha.trans (add_le_add le_rfl (le_mul_of_one_le_right
    (defect_pos L h μ.nn) (total_ge ..)))

def Dominates (g : Grid L s) (h ε : ℝ) :=
  ∀ B : Finset (Site L), B.card ≤ 2 → ∀ F : Story L → ℝ,
  (∀ r : Story L, r.length = g.n+g.n → F r ∈ Set.Icc (0:ℝ) 1) →
  (∀ r : Story L, r.length = g.n+g.n → F (record B r) = F r) →
    paintLaw g.p (g.n+g.n) h F ≤ fee * g.p.run (g.n+g.n) F + ε

theorem dominates (g : Grid L s) (hu : Safe g.p (g.n+g.n) h)
    (hd : defect L h g.p.d ≤ ε) : Dominates g h ε := by
  intro B hb F hF he
  obtain ⟨n,hn,hk⟩ : ∃ n, 0 < n ∧ g.n+g.n = 4*n := by
    obtain ⟨n,hk⟩ := g.even
    exact ⟨n,by have := g.pos; omega,by omega⟩
  rw [hk] at hu hF he ⊢
  exact (hu.bound hn hb hF he).trans (add_le_add le_rfl hd)

theorem defect_zero (L : ℕ) [NeZero L] (s h : ℝ) :
    Tendsto (fun g : Grid L s => defect L h g.p.d) (fine L s) (𝓝 0) := by
  simpa only [zero_mul,mul_zero] using!
    ((Grid.vanishes L s).mul_const (Fintype.card (Edge L):ℝ)).const_mul (value h (1:Op (Site L)))

theorem T1 : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → ∀ᶠ k in atTop,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : Grid (side k) s in fine (side k) s, Dominates g h ε := by
  filter_upwards [static,eventually_ge_atTop (0:ℝ)] with s hs ht h hh
  filter_upwards [hs h hh] with k hk ε he
  filter_upwards [safe ht hk,(defect_zero (side k) s h).eventually_le_const he]
    with g hg hd using dominates g hg hd

end Dyson.Tracks
