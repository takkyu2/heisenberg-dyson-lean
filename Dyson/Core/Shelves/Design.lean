module
public import Dyson.Core.Watch.Comparison

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}

structure Width (s : ℝ) (m k : ℕ) : Prop where
  pos : 0 < k
  low : shortTime m * k ≤ s
  high : s ≤ 2*shortTime m*k

theorem width_exists (hs : Bracket s m) : ∃ k, Width s m k := by
  let k := ⌊s/shortTime m⌋₊
  have hb := (short_unit m).1
  have h₁ : (k:ℝ) ≤ s/shortTime m := Nat.floor_le (div_nonneg hs.pos.le hb.le)
  have h₂ : s/shortTime m < k+1 := Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ hb).mp h₂
  have hk : (1:ℝ) ≤ k := by nlinarith [short_le hs]
  exact ⟨k,⟨by exact_mod_cast hk,by linarith [(le_div_iff₀ hb).mp h₁],by nlinarith⟩⟩

theorem Width.bound (hw : Width s m k) (_hp : 0 < p) (hn : p*n = s) (hk : k ∣ n) :
    shortTime m ≤ p*(n/k:ℕ) ∧ p*(n/k:ℕ) ≤ 2*shortTime m := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hw.pos
  have hh : p*(n/k:ℕ)*k = s := by
    rw [mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hk,hn]
  exact ⟨(mul_le_mul_iff_left₀ hk').mp (hw.low.trans_eq hh.symm), (mul_le_mul_iff_left₀ hk').mp
    (hh.le.trans hw.high)⟩

theorem design (hs : Bracket s m) (hc : Frozen m) (hl : Spacious L m)
    (hm : Mesh L s m U) (hp : dt s m U ∈ Set.Icc (0:ℝ) 1)
    (hw : Width s m k) (hk : k ∣ slices m U)
    (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L m)) :
    ∃ t w : Rows L hp (slices m U), Order L m (slices m U/k) (slices m U) s z hp t w := by
  have hn := slices_pos m hm.large
  have hv : dt s m U*slices m U=s := div_mul_cancel₀ _ (by positivity)
  have hu := hw.bound (hs.time hm.large).pos hv hk
  obtain ⟨hb,hg⟩ := hu
  obtain ⟨t,w,htw,he,hnoise⟩ := early L hp (Nat.div_le_self _ k)
  have hz' : z ∈ Set.Ico (0:ℝ) 1 := ⟨hz.1,hz.2.trans_lt (edgeOf_lt _ _)⟩
  have hzz := Set.Ico_subset_Icc_self hz'
  refine ⟨t,w,⟨block_min _,hl.room,short_unit _,hb,hg.trans (short_le hs),hv.le,hp,
    by linarith [hm.speed],hz'⟩,htw,he,?_⟩
  intro N
  refine ⟨hzz,hc.2.1,block_min _,fun S hS hsp _ =>
    check_sparse hs hc.1.1 hl.big hm hp hz hS hsp,?_⟩
  intro S ha
  have hsig := hc.1.signals hs hm.large hg
  have hi : rateBase m ≤ quota m := le_mul_of_one_le_left (rate_unit m).1.le
    (one_le_exp_iff.mpr (by norm_num))
  have hu := tape_ok L hp (slices m U)
  let d := blockSize m
  have he' (i) := ((hnoise d i).add ((hu.1.boost_col hp hm.speed (zone d i) hu.2 i).scale
    (show (0:ℝ) ≤ ((2:ℝ)^d)⁻¹ by positivity))).mono
    (hsig.trans (pow_le_pow_left₀ (rate_unit m).1.le hi 108))
  apply prob_cost hzz (t := tape L hp (slices m U)) S _ (zone d)
    (fun i hi j hj hij => zones_disjoint (ha i hi j hj hij)) (fun i _ => he' i)
  intro r B h i hi
  simpa only [flags,htw,d,Bridge.col] using alarm_one hp.1 (h i hi)

end Dyson.Core.Shelves
