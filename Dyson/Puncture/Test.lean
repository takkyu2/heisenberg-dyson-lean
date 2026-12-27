module
public import Dyson.Puncture.Walls

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {a b z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

attribute [local irreducible] Dyson.Core.Geometry.ball
open Dyson.Core.Pass.Track

theorem Runs.estimate (ha : Runs D p (4*T) d) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (ht : Timing p T k r) (hw : Window L r n)
    (hP : P.Nonempty) (hd : Disjoint P D) (ho : Overlap P r A) (hA : 0 ≤ A)
    (hn : 0 ≤ δ) (h : Threat D (4*T) p z r n δ) :
    d.trial.fully z P ≤ (modeTerm L P.card z +
      defect A k (err L p (4*T)) (stray p (4*T) r + δ))^P.card := by
  have hc := ha.checked hp
  let F := fun s B => (raise D (d.track s B)).price P k r n T z A
  have he : d.trial.fully z P ≤ (2*(assess d.trial z P F / P.card))^P.card := by
    apply hc.full.bound hz
    intro s B hb v hv hm
    rw [← pipe_raise D]
    apply (hc.valid s B).return_bound ht hw _ _ ho hA hv hm ⟨hz.1,hz.2.le⟩
    · change Disjoint P ((d.track s B).state 0 ∪ D)
      rw [track,start]
      exact Finset.disjoint_union_right.mpr ⟨hb.1.symm,hd⟩
    · change Disjoint P ((d.track s B).state (4*T) ∪ D)
      rw [hc.state,Trial.next,hb.2.1]
      exact Finset.disjoint_union_right.mpr ⟨hb.1.symm,hd⟩
  have hg := hc.price_nonneg hz hA P k r n
  refine he.trans (pow_le_pow_left₀ ?_ ?_ _)
  · dsimp only [F]; positivity
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (ha.price_le hp ⟨hz.1,hz.2.le⟩ h hA P k) (Nat.cast_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans (cost_base L ht.time (card_pos.mpr hP) hA hn)

def requests (D : Finset (Site L)) (N : ℕ) (p : ℝ) : Set (Query (Site L)) :=
  {q | ∃ d : Circuit L, Runs D p N d ∧ ∃ P, ∃ h : P.Nonempty, Sparse P ∧
    Disjoint P D ∧ q = ask d P h}

theorem asks (h : Runs D p N d) (hP : P.Nonempty) (hs : Sparse P) (hd : Disjoint P D) :
    ask d P hP ∈ requests D N p := ⟨d,h,P,hP,hs,hd,rfl⟩

def covered (D : Finset (Site L)) (N : ℕ) (p a z : ℝ) :=
  ValidAt (requests D N p) (gap L a) a z

def tight (i : ℕ) := 1 / dyad i ^ 9

def length (i : ℕ) := 36*i + 6

theorem tight_pos (i : ℕ) : 0 < tight i := by have := dyad_pos i; unfold tight; positivity

theorem tight_le (i : ℕ) : tight i ≤ smallRate i :=
  one_div_le_one_div_of_le (by have := dyad_pos i; positivity)
    (pow_le_pow_right₀ (dyad_ge _) (by decide))

theorem sdiff (hd : D.card ≤ 2) (h : 6 ≤ P.card) :
    6*P.card ≤ 9*(P \ D).card ∧ (P \ D).Nonempty := by
  have := card_sdiff_add_card_inter P D
  have : (P ∩ D).card ≤ D.card := card_le_card inter_subset_right
  rw [← card_pos]
  omega

theorem inflation (hd : D.card ≤ 2) (h : 6 ≤ P.card) (i : ℕ) :
    inflated (tight i) ^ (P \ D).card ≤ inflated (smallRate i) ^ P.card := by
  have := dyad_pos i
  rw [inflated,inflated,mul_pow,mul_pow]
  apply mul_le_mul (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) (card_le_card sdiff_subset))
    _ (by have := tight_pos i; positivity) (by positivity)
  rw [tight,smallRate,div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (dyad_ge _) (sdiff hd h).1)

theorem checks (hd : D.card ≤ 2) (w : Wide L (tight i) K)
    (hr : Runs D p N d) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ y ∈ Set.Icc (0:ℝ) z, covered D N p (tight i) y) :
    Checks D d.trial z (cut L (tight i)) (inflated (smallRate i)) := by
  intro P hP hS
  have hp := gap_pos L w.range.1
  have hs := hS.sub (show P \ D ⊆ P from sdiff_subset)
  have hc : gap L (tight i) * (P \ D).card ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.card) hp.le).trans w.moving⟩
  have ht := large_test w.range.1.le hz h (asks hr (sdiff hd hP).2 hs sdiff_disjoint)
    hc (cut L (tight i))
  refine le_trans ?_ (le_trans (ht.trans (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le w.range.1.le)
    (cut_inflation L w.range.1) _)) (inflation hd hP i))
  change _ ≤ d.trial.small z (P \ D) _
  rw [← Trial.event_small]
  apply d.trial.statistic_mono hz
  intro B
  have he : P ⊆ B ∪ D → P \ D ⊆ B :=
    fun h x hx => (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have hh : B.card ≤ (B ∪ D).card := card_le_card subset_union_left
  split_ifs <;> first | (solve | norm_num) | grind

theorem density_rate (hd : D.card ≤ 2) (hc : P.card = length i) :
    tight i ^ (P \ D).card ≤ (3/2*tight i)^length i := by
  have := card_sdiff_add_card_inter P D
  have : (P ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have ht : (dyad i)^(9*2) ≤ (3/2:ℝ)^length i := by
    rw [dyad,← pow_mul,mul_comm]
    calc
      (2:ℝ)^(9*2*i) ≤ ((3/2:ℝ)^2)^(9*2*i) := pow_le_pow_left₀ (by norm_num)
        (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by unfold length; omega)
  have hi := dyad_pos i
  rw [mul_pow,tight,div_pow,div_pow (1:ℝ) (dyad i ^ 9) (length i),one_pow,one_pow,← pow_mul,← pow_mul,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (dyad_ge _) (by omega)

end Dyson.Puncture
