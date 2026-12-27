module
public import Dyson.Core.Labels.Approx

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}
open Dyson.Core.Geometry Process MeasureTheory
variable [NeZero q] {μ : ProbabilityMeasure Ω}
variable {v : Point}
variable {F : Ω → (ι → Bool) → ℝ} {w : ι → Point}

def observe (L q : ℕ) [NeZero L] (s h : ℝ) (w : ι → Point) (F : Ω → (ι → Bool) → ℝ) :=
  R (L:=L) (q:=q) s h (fun u x B => F (atSite u x) (marks w x B))

theorem C7 (hμ : Realizes s μ) (H : Ordered s) (hf : Local F)
    (hF : ∀ ω b, |F ω b| ≤ 1) (w : ι → Point)
    {j b : I → ℕ} [∀ i, NeZero (b i)] {f : I → ℝ} (hj : Tendsto j l atTop)
    (hb : ∀ d : ℕ, d ≠ 0 → ∀ᶠ i in l, d ∣ b i)
    (ht : Tendsto f l (𝓝 0)) (hc : Tendsto (fun i => f i * (side (j i):ℝ)^3) l atTop) :
    Tendsto (fun i => observe (side (j i)) (b i) s (f i) w F) l (𝓝 (read μ F (full w))) := by
  have hp : ∀ᶠ i in l, 0 ≤ f i := by
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with i hi
    exact (pos_of_mul_pos_left hi (volume_pos _).le).le
  let c := (Fintype.card ι : ℝ)
  let y := read μ F (full w)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₁ := (((OrbitLaw.density hμ H).sub_const (2*m s)).const_mul 2).const_mul c
  have hk := (h₁.add ((full_limit μ hf hF w).sub_const y).abs)
  change Tendsto _ _ (𝓝 (c*(2*(2*m s-2*m s)) + |y-y|)) at hk
  simp only [sub_self,mul_zero,abs_zero,add_zero] at hk
  obtain ⟨r,hr⟩ := (hk.eventually (gt_mem_nhds he)).exists
  have h₂ := ((((budget s).tendsto_atTop_zero.const_mul (r:ℝ)).const_add
    (OrbitLaw.tail μ r - 2*m s)).const_mul 2).const_mul c
  have hk' := h₂.add ((stretch_limit hμ H hf hF w r).sub_const y).abs
  rw [mul_zero,add_zero] at hk'
  obtain ⟨n,hn⟩ := (hk'.eventually (gt_mem_nhds hr)).exists
  have h₃ := ((bulk_limit hμ H r hj hp ht).sub ((polarized H hj ht hc).const_mul 2)).add
    ((ht.const_mul 2).mul_const (r:ℝ))
  have hu := ((h₃.add_const (r*Ledger.err s (zoom n+1))).const_mul 2).const_mul c
  have hy := (short_test hf w r (zoom n)).test hμ H hj hb hp ht
  have hw := hu.add (hy.sub_const y).abs
  rw [mul_zero,zero_mul,add_zero] at hw
  filter_upwards [hw.eventually (gt_mem_nhds hn),hp,hb (zoom n+1) (by omega),
    hj.eventually (eventually_gt_atTop (r*(zoom n+1)))] with i hi hp' hq hL
  rw [Real.dist_eq]
  have ha := comparing hF w H.warm.le hp' hq
    (L:=side (j i)) (r:=r) (by unfold side;omega)
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add ha le_rfl).trans_lt hi)

end Dyson.Core.Labels
