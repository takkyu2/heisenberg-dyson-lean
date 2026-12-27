module
public import Dyson.Core.Bridge.Wide
public import Dyson.Core.Dilute.Rows

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}
open Dilute Filter Topology
variable {m U R : ℕ}


theorem split_time (hp : 0 < p) (hb : p ≤ b) (hs : 2*b ≤ s) (hn : p*n = s) :
    ∃ k ≤ n, b ≤ p*k ∧ p*k ≤ 2*b := by
  let k := ⌈b/p⌉₊
  have h : b ≤ p*k := by rw [mul_comm]; exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h' : (k:ℝ) < b/p+1 := Nat.ceil_lt_add_one (by have := hp.trans_le hb; positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at h'
  have ht : p*k ≤ 2*b := by nlinarith
  have hk : (k:ℝ) ≤ n := (mul_le_mul_iff_right₀ hp).mp (ht.trans (hs.trans_eq hn.symm))
  exact ⟨k,by exact_mod_cast hk,h,ht⟩

theorem join_value (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n) :
    raw ((many L hp k).join (many L hp (n-k))) = raw (meshRun L p n) := by
  funext f
  rw [mesh_value L hp]
  have hr := (represent_many L hp k).seq (represent_many L hp (n-k))
  rw [← pow_add,Nat.add_sub_of_le hk] at hr
  simpa only [idle_left,raw] using! hr 1 f

attribute [local irreducible] choices thinTax

theorem Sufficient.obtain_run (ha : Sufficient m) (hs : Bracket s m)
    (hl : Spacious L m) (hz : Bright L z) (hτ : 0 < τ) (hq : 1-z=τ^2) :
    ∀ᶠ U in atTop, ∃ (a : Circuit L) (t w : a.Ω → Strip L) (k : ℕ),
      Run a.trial t w (blockSize m) k (slices m U) s (shortTime m) (dt s m U) z
        (rateBase m) τ ∧ raw a = raw (meshRun L (dt s m U) (slices m U)) := by
  have he : Tendsto (fun U => size L * (4 * dt s m U)) atTop (𝓝 0) := by
    simpa using ((dt_zero s m).const_mul 4).const_mul (size L)
  filter_upwards [mesh_eventually L s m,(dt_zero s m).eventually
    (gt_mem_nhds (short_unit m).1),he.eventually (gt_mem_nhds hτ)] with U hm h1 h2
  have hp := hm.interval hs
  have hn := slices_pos m hm.large
  have ht : dt s m U*slices m U=s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k,hk,hb,hc⟩ := split_time (hs.time hm.large).pos h1.le (short_le hs) ht
  obtain ⟨t,ht',he'⟩ := many_program L hp k
  obtain ⟨w,hw,hf⟩ := many_program L hp (slices m U-k)
  have hall : ∀ i, edges (concat t w i) = rounds L (slices m U) := by
    rintro ⟨i,j⟩
    change edges (t i ++ w j) = _
    rw [show edges (t i ++ w j) = edges (t i) ++ edges (w j) from List.map_append,
      he',hf,← round_add,Nat.add_sub_of_le hk]
  let a := (many L hp k).join (many L hp (slices m U-k))
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1.1,hz.1.2.le⟩
  have hd : Circuit.Built (dt s m U) (slices m U) a := by
    have h := (many_built L hp k).join (many_built L hp (slices m U-k))
    rw [Nat.add_sub_of_le hk] at h; exact h
  refine ⟨a,fun i => t i.1,fun i => w i.2,k,?_,join_value L hp hk⟩
  refine ⟨⟨block_min _,hl.room,short_unit _,hb,hc.trans (short_le hs),ht.le,hp,
    by linarith [hm.speed],hz.1⟩,?_,ha.2.2,ht'.seq hw,fun i => he' i.1,hall,hτ,hq,
    marks_rare (ht'.seq hw) hall hn hz' h2.le⟩
  refine ⟨hz',⟨(rate_unit m).1.le,(rate_unit m).2⟩,block_min _,?_,
    alarm_test ht' hw hp hm.speed he' hall hz' (ha.signals hs hm.large hc)⟩
  intro S hS hsp hh
  rw [← rate_scale]
  exact hm.sparse hs ha.1 hl.big (hl.edge hz) hd hS hsp (hl.probe hz hh)

end Dyson.Core.Bridge
