module
public import Dyson.Core.FieldLaw.Deviation

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}
open Dyson.Core.Geometry
variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]

open Real

theorem Ordered.nearby (H : Ordered s) (w : ι → Point × Fin 3)
    (hG : ∀ u, |G u| ≤ 1) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) h,
      |expectationAt (side n) s t w G - expectationAt (side n) s h w G| < ε := by
  let δ := min (ε/4) 1
  have hd : δ ∈ Set.Ioc (0:ℝ) 1 := ⟨by unfold δ;positivity,min_le_right _ _⟩
  have hb := precision_pos H.warm.le (Nat.cast_nonneg (Fintype.card ι)) hd.1
  filter_upwards [H.transfer hb] with h hh
  filter_upwards [hh.2 (2*exp 1) (by positivity) δ hd.1] with n hn
  intro t ht
  let L := side n
  let F := fun x : Site L => sight w G x
  let A := deviation F δ (observe s h (totalView F))
  have hv : 0 < (Fintype.card (Site L):ℝ) := by rw [volume,Nat.cast_pow];exact volume_pos _
  have hc := (local_sight w (Function.injective_id (α:=Site L)) hG).tail
    (show 2 ∣ L from ⟨_,rfl⟩) H.warm.le hh.1 hd hv
  rw [volume,Nat.cast_pow] at hc
  have ht' : observe s t A < δ := hn t ht k (NeZero.pos k) (fun u => A u.2)
    (fun u => by unfold A deviation;split <;> simp) hc
  have ha : δ ≤ ε/4 := min_le_left _ _
  exact (centers H.warm.le h t (fun x : Site L => x) w hG hd.1.le hv).trans_lt
    (show δ+2*observe s t A < ε by linarith)

theorem Ordered.approx (H : Ordered s) (w : ι → Point × Fin 3)
    (hG : ∀ u, |G u| ≤ 1) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) h,
      |expectationAt (side n) s t w G - fieldValue s h w G| < ε := by
  have hd : 0 < ε/2 := half_pos he
  filter_upwards [H.nearby w hG hd, self_mem_nhdsWithin,
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with h ht hh h1
  filter_upwards [ht,Metric.tendsto_nhds.mp (field_limit H.warm.le ⟨hh,h1⟩ w hG) _ hd]
    with n hn hv
  intro t h'
  rw [Real.dist_eq] at hv
  exact (abs_sub_le _ (expectationAt (side n) s h w G) _).trans_lt (by linarith [hn t h'])

def infinite (s : ℝ) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) :=
  limUnder atTop (fun n => expectationAt (side n) s 0 w G)

theorem Ordered.C2 (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1) :
    Tendsto (fun n => expectationAt (side n) s 0 w G) atTop (𝓝 (infinite s w G)) := by
  suffices CauchySeq (fun n => expectationAt (side n) s 0 w G) by
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete this
    rwa [infinite,hx.limUnder_eq]
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨h,hh,hp⟩ := ((H.approx w hG (half_pos he)).and self_mem_nhdsWithin).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨N,?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 h := ⟨le_rfl,le_of_lt hp⟩
  intro i hi j hj
  rw [Real.dist_eq]
  refine (abs_sub_le _ (fieldValue s h w G) _).trans_lt ?_
  rw [abs_sub_comm (fieldValue s h w G)]
  linarith [hN i hi 0 h0,hN j hj 0 h0]

theorem Ordered.right (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1) :
    Tendsto (fun h => fieldValue s h w G) (𝓝[>] (0:ℝ)) (𝓝 (infinite s w G)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [H.approx w hG (half_pos he),self_mem_nhdsWithin] with h hh hp
  obtain ⟨n,hn,hc⟩ := (hh.and (Metric.tendsto_nhds.mp (H.C2 w hG) _ (half_pos he))).exists
  rw [Real.dist_eq] at hc ⊢
  rw [abs_sub_comm]
  refine (abs_sub_le _ (expectationAt (side n) s 0 w G) _).trans_lt ?_
  rw [abs_sub_comm (infinite s w G)]
  linarith [hn 0 ⟨le_rfl,le_of_lt hp⟩]

theorem Ordered.uniform (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1)
    (he : 0 < ε) : ∃ h > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) h,
      |expectationAt (side n) s t w G - infinite s w G| < ε := by
  have ha := Metric.tendsto_nhds.mp (H.right w hG) _ (half_pos he)
  obtain ⟨h,hh,hb,hp⟩ := ((H.approx w hG (half_pos he)).and (ha.and self_mem_nhdsWithin)).exists
  refine ⟨h,hp,?_⟩
  filter_upwards [hh] with n hn
  intro t ht
  rw [Real.dist_eq] at hb
  exact (abs_sub_le _ (fieldValue s h w G) _).trans_lt (by linarith [hn t ht])

theorem Ordered.C7 (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1)
    {I : Type} {l : Filter I} {j : I → ℕ} {f : I → ℝ}
    (hj : Tendsto j l atTop) (hp : ∀ᶠ i in l, 0 ≤ f i) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => expectationAt (side (j i)) s (f i) w G) l (𝓝 (infinite s w G)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨h,hh,ht⟩ := H.uniform w hG he
  filter_upwards [hj.eventually ht,hp,hf.eventually_le_const hh] with i hi ha hb
  rw [Real.dist_eq]; exact hi _ ⟨ha,hb⟩

end Dyson.Core.FieldLaw
