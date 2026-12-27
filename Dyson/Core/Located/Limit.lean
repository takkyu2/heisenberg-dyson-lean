module
public import Dyson.Core.Located.Error

@[expose] public section
noncomputable section
namespace Dyson.Core.Located
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw Labels Dyson.Core.Geometry Process
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {a : Lift α} {B : Finset α} {l : Filter I} {w : ι → Point}

def converges (x : ℕ → ℝ) : Prop := ∃ y, Tendsto x atTop (𝓝 y)
variable {x y : ℕ → ℝ}

theorem converges.congr (hx : converges x) (he : ∀ n, x n = y n) : converges y := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,ha.congr he⟩

theorem converges.sub (hx : converges x) (hy : converges y) :
    converges (fun n => x n - y n) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,ha.sub hb⟩

theorem converges.sum (f : ι → ℕ → ℝ) (hf : ∀ i, converges (f i)) :
    converges (fun n => ∑ i, f i n) := by
  choose g hg using hf
  exact ⟨_,tendsto_finsetSum _ fun i _ => hg i⟩

theorem approximate (hx : ∀ ε > 0, ∃ y : ℕ → ℝ,
    converges y ∧ ∀ᶠ n in atTop, |x n - y n| ≤ ε) : converges x := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have hd : 0 < ε/5 := by positivity
  obtain ⟨y,⟨a,ha⟩,h⟩ := hx _ hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (Metric.tendsto_nhds.mp ha _ hd))
  refine ⟨N,fun n hn => ?_⟩
  have h₁ := hN n hn
  have h₂ := hN N le_rfl
  rw [Real.dist_eq] at h₁ h₂ ⊢
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp h₁.1,abs_le.mp h₂.1,abs_lt.mp h₁.2,abs_lt.mp h₂.2]

theorem fixed_local (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) {G : Ω → ℝ}
    (hg : Local G) :
    converges (fun j => clock s h (fun u : Room (side j) (res j) => G (Process.code u))) := by
  obtain ⟨D,F,rfl⟩ := hg.realize
  let w := fun i : D => i.val.1
  let a := fun i : D => i.val.2
  let q := Process.mesh a
  obtain ⟨c,_,Y,hY,he⟩ := FieldLaw.normalize (decoder (q:=q) a F)
  refine ⟨_,((Boundary.field_limit hs hh w hY).const_mul c).congr' ?_⟩
  filter_upwards [res_mul q (NeZero.ne q)] with j hj
  rw [← site_scale,← he,← grid_integral hs h (fits a) hj w F,integral_push]

theorem fixed_set (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) (S : Finset Point)
    {G : Ω → ℝ} (hg : Local G) (hG : ∀ ω, |G ω| ≤ 1) :
    converges (fun j => R (L:=side j) (q:=res j) s h (withSet S G)) := by
  apply approximate
  intro ε he
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-h)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh.1))
  have ht := hz.const_mul 2
  rw [mul_zero] at ht
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds he)).exists
  have hn := ((budget s).tendsto_atTop_zero.const_mul ((S.card:ℝ)*r)).const_add (2*exp (-h)^r)
  rw [mul_zero,add_zero] at hn
  obtain ⟨n,hN⟩ := (hn.eventually (gt_mem_nhds hr)).exists
  refine ⟨_,fixed_local hs hh (hg.pair (local_cut h r (zoom n) S) (· * ·)),?_⟩
  filter_upwards [match_in h r (zoom n) S,res_mul (zoom n+1) (by omega)] with j hj hq
  exact (R_probes hs hh.1.le S hG hq (hj (res j))).trans hN.le

end Dyson.Core.Located
