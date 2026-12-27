module
public import Dyson.Core.Pointed.LocalLimit
public import Dyson.Core.Pointed.Cut

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}

variable [φ.NeBot]

theorem Empirical.second (h : Empirical φ) (H : Fine s φ) :
    Settles φ (fun M => M.flow fun e => dx e^2) := (quadratic H).settles h

theorem Empirical.corr (h : Empirical φ) (H : Fine s φ) (j : ℕ) :
    Settles φ (fun M => Pointed.corr M j) := by
  apply Settles.close
  intro ε he
  obtain ⟨C,hC⟩ := exists_gt (max (rate s/ε) 0)
  have hp := lt_of_le_of_lt (le_max_right _ _) hC
  have hb : Observable φ (truncated C j) := ((drift H).iter H j).apply H hp (cap_bound hp)
  refine ⟨_,hb.settles h,?_⟩
  filter_upwards [H.time] with M hM
  apply (cut_error hp M j).trans
  rw [hM,div_le_iff₀' hp]
  exact ((div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hC)).le

theorem Empirical.truncated (h : Empirical φ) (H : Fine s φ) (hz : Settles φ Model.z)
    (k : ℕ) : Settles φ (fun M => approx M k) :=
  (h.second H).add (((show Settles φ (fun _ => 2) from ⟨_,tendsto_const_nhds⟩).mul hz).mul
    (Settles.sum (Finset.range k) (fun j M => M.z^j*Pointed.corr M j)
      fun j => (hz.pow j).mul (h.corr H j)))

theorem Empirical.response (he : Empirical φ) (H : Fine s φ) (hh : 0 < h)
    (hf : ∀ᶠ M in φ, M.h = h) (hc : ∀ᶠ M in φ, Pointed.response M ≤ C) :
    Settles φ Pointed.response := by
  let z := exp (-h)
  have hz : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have ht : Settles φ Model.z := ⟨z,tendsto_const_nhds.congr'
    (hf.mono fun M hm => by rw [Model.z,hm])⟩
  have hv := (((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hz).comp
    (tendsto_add_atTop_nat 1)).mul_const (rate s + C / (1-z)))
  rw [zero_mul] at hv
  apply Settles.close
  intro ε hε
  obtain ⟨k,hk⟩ := (hv.eventually (gt_mem_nhds hε)).exists
  refine ⟨_,he.truncated H ht k,?_⟩
  filter_upwards [hf,hc,H.time] with M hm hu hM
  apply (truncate_error M k).trans
  rw [hM,show M.z = z by rw [Model.z,hm]]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right hu (sub_pos.mpr hz).le)) (pow_nonneg (exp_pos _).le _)).trans
      (le_of_lt hk)

end Dyson.Core.Pointed
