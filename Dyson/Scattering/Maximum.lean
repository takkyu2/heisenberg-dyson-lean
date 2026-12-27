module
public import Dyson.Scattering.Relative

/-! A maximum principle on the punctured lattice. No irreducibility or
heat-kernel estimate is assumed. One outward step in the first coordinate
suffices at an extremal maximizer. -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Dyson.Cubic

theorem outward (p : Site) : ∃ v ∈ dirs, p+v ≠ 0 ∧ |p.1| < |(p+v).1| := by
  by_cases hp : 0 ≤ p.1
  · refine ⟨e₁, by decide, ?_, ?_⟩
    · intro h
      have h' := congrArg Prod.fst h
      simp only [e₁, Prod.fst_add, Prod.fst_zero] at h'
      omega
    · simp only [e₁, Prod.fst_add]; rw [abs_of_nonneg hp, abs_of_nonneg (by omega)]; omega
  · refine ⟨-e₁, by decide, ?_, ?_⟩
    · intro h
      have h' := congrArg Prod.fst h
      simp only [e₁, Prod.fst_add, Prod.fst_neg, Prod.fst_zero] at h'
      omega
    · simp only [e₁, Prod.fst_add, Prod.fst_neg]
      rw [abs_of_neg (by omega : p.1 < 0), abs_of_neg (by omega)]; omega

private theorem propagate {f : Site → ℝ} {p : Site} (hp : p ≠ 0)
    (hmax : ∀ q, q ≠ 0 → f q ≤ f p) (hs : f p ≤ step f p)
    {v : Site} (hv : v ∈ dirs) (h0 : p+v ≠ 0) : f (p+v) = f p := by
  by_contra hh
  have hl := lt_of_le_of_ne (hmax _ h0) hh
  have lt : ∑ w ∈ dirs, tickets f p w < ∑ _w ∈ dirs, 2*f p := by
    apply sum_lt_sum
    · intro w _
      unfold tickets
      split
      · linarith only [hmax _ (neg_ne_zero.mpr hp)]
      · exact mul_le_mul_of_nonneg_left (hmax _ ‹_›) (by norm_num)
    · exact ⟨v,hv,by rw [tickets, ite_eq_right h0]; linarith only [hl]⟩
  rw [step, ite_eq_right hp] at hs
  rw [sum_const, nsmul_eq_mul, dirs_card] at lt
  push_cast at lt
  linarith only [lt,hs]

theorem maximum {f : Site → ℝ} (hd : Tendsto f cofinite (𝓝 0))
    (hs : ∀ p, p ≠ 0 → f p ≤ step f p) (p : Site) (hp : p ≠ 0) : f p ≤ 0 := by
  classical
  by_contra! h
  have ha : {q | q ≠ 0 ∧ f p ≤ f q}.Finite :=
    (eventually_cofinite.mp (hd.eventually (gt_mem_nhds h))).subset
      (fun q hq => not_lt.mpr hq.2)
  let A := ha.toFinset
  have ha' (q : Site) : q ∈ A ↔ q ≠ 0 ∧ f p ≤ f q := by simp [A]
  obtain ⟨z,hz,hz'⟩ := A.exists_max_image f ⟨p,(ha' _).mpr ⟨hp,le_rfl⟩⟩
  let U := A.filter (fun q => f q = f z)
  obtain ⟨y,hy,hy'⟩ := U.exists_max_image (fun q => |q.1|) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hyA,hye⟩ := mem_filter.mp hy
  obtain ⟨hy0,hyl⟩ := (ha' _).mp hyA
  have hmax (q : Site) (hq : q ≠ 0) : f q ≤ f y := by
    by_cases h' : f p ≤ f q
    · rw [hye]; exact hz' _ ((ha' _).mpr ⟨hq,h'⟩)
    · exact (le_of_not_ge h').trans hyl
  obtain ⟨v,hv,h0,hgt⟩ := outward y
  have he := propagate hy0 hmax (hs _ hy0) hv h0
  have hm : y+v ∈ U := mem_filter.mpr
    ⟨(ha' _).mpr ⟨h0, hyl.trans he.ge⟩, he.trans hye⟩
  exact hgt.not_ge (hy' _ hm)

theorem potential_nonneg (p : Site) (hp : p ≠ 0) : 0 ≤ potential p := by
  have hd : Tendsto (fun q => 0 - potential q) cofinite (𝓝 0) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (0:ℝ))).sub potential_decay
  have hs : ∀ q : Site, q ≠ 0 → 0-potential q ≤ step (fun y => 0-potential y) q := by
    intro q _
    simp only [step_sub (fun _ => 0) potential, step_const]
    linarith only [potential_equation q,source_nonneg q]
  exact sub_nonpos.mp (maximum hd hs p hp)

theorem unique_decaying {f : Site → ℝ} (hd : Tendsto f cofinite (𝓝 0))
    (hs : ∀ p, p ≠ 0 → 12*(f p - step f p) = source p)
    (p : Site) (hp : p ≠ 0) : f p = potential p := by
  have hsub {a b : Site → ℝ} (ha : Tendsto a cofinite (𝓝 0)) (hb : Tendsto b cofinite (𝓝 0))
      (he : ∀ q, q ≠ 0 → a q - step a q = b q - step b q) : a p ≤ b p := by
    have hzero : Tendsto (fun q => a q - b q) cofinite (𝓝 0) := by
      simpa only [sub_zero] using ha.sub hb
    refine sub_nonpos.mp (maximum hzero (fun q hq => ?_) p hp)
    rw [step_sub]; linarith only [he q hq]
  apply le_antisymm
  · apply hsub hd potential_decay; intro q hq
    linarith only [hs q hq, potential_equation q]
  · apply hsub potential_decay hd; intro q hq
    linarith only [hs q hq, potential_equation q]

end Dyson.Cubic
