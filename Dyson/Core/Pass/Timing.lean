module
public import Dyson.Core.Pass.Mixed

/-! A fixed quarter-period for smoothing. The integer length k
and the starting radius r can remain fixed while the number of
sweeps tends to infinity. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network

structure Timing (p : ℝ) (T k r : ℕ) : Prop where
  pos : 0 < p
  time : 0 < T
  length : 0 < k
  scales : ∃ m, radius k m = r
  smooth : ∃ U j : ℕ, 0 < U ∧ 32*smoothCoeff ≤ p*U ∧ k = 2^j ∧ T = U*k^2

variable {L r n k T t : ℕ} {p : ℝ}

theorem Timing.enough (ht : Timing p T k r) : (k:ℝ)^2 ≤ p*T := by
  obtain ⟨U,j,_,hb,_,he⟩ := ht.smooth
  rw [he,Nat.cast_mul,Nat.cast_pow,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _)
    ((by norm_num [smoothCoeff,vol] : (1:ℝ) ≤ 32*smoothCoeff).trans hb)

namespace Track

variable [NeZero L] {x : Site L} {S : Finset (Site L)}
variable {a : Track L} {v : Site L → ℝ} {A : ℝ}

def cloud (a : Track L) (S : Finset (Site L)) (r n T : ℕ) :=
  ∑ i ∈ S, a.errors r n (4*T) i

def bound (a : Track L) (S : Finset (Site L)) (k r n T : ℕ) :=
  S.card * (16*massCoeff/(k:ℝ)^3 + a.loss (4*T)) + 16*a.cloud S r n T/T

theorem Valid.broad (ha : a.Valid p (4*T)) (ht : Timing p T k r) (hw : Window L r n)
    (hs : Disjoint S (a.state 0)) (h1 : T ≤ t) (h2 : t ≤ 4*T) :
    concentration S (a.pipe 0 t) ≤ a.bound S k r n T := by
  obtain ⟨U,j,hu,hb,he,hT⟩ := ht.smooth
  obtain ⟨l,hl⟩ := ht.scales
  have hm (i : Site L) (hi : i ∈ S) :
      norm2 (a.spread i t) ≤ heatBound k T (a.errors r n (4*T) i) (a.loss (4*T)) := by
    apply (ha.shrink _ h1 h2).trans
    have hk := (radius_ge k l).trans_eq hl
    have hn : U*(2^j)^2 = T := by rw [← he,hT]
    rw [he] at hk
    have hd := ha.diffuse ht.pos hw (disjoint_left.mp hs hi) hu hb hk (by omega)
    rw [hn,← he] at hd
    exact hd
  have hs' := sum_le_sum hm
  simp only [heatBound,sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.sum_div,
    ← Finset.mul_sum] at hs'
  unfold bound cloud; rw [mul_add]
  exact hs'

theorem Valid.midpoint (ha : a.Valid p (4*T)) (S : Finset (Site L)) (ht : t ≤ 2*T) :
    norm2 ((a.pipe 0 (2*T))ᵀ *ᵥ flag S) ≤ norm2 ((a.pipe 0 t)ᵀ *ᵥ flag S) := by
  have he := a.pipe_split 0 t (2*T-t)
  rw [Nat.add_sub_of_le ht,zero_add] at he
  rw [he,transpose_mul,← mulVec_mulVec]
  exact (ha.flow (show t+(2*T-t) ≤ 4*T by omega)).transpose.contract _

def charge (a : Track L) (S : Finset (Site L)) (T : ℕ) (v : Site L → ℝ) :=
  norm2 ((a.pipe 0 (2*T))ᵀ *ᵥ flag S) / 2 + flag S ⬝ᵥ (a.pipe 0 (4*T) *ᵥ v)

def provision (a : Track L) (S : Finset (Site L)) (k r n T : ℕ) (A : ℝ) :=
  fee * A * (a.bound S k r n T + S.card/(k:ℝ)^3)

theorem Valid.at_time (ha : a.Valid p (4*T)) (ht : Timing p T k r) (hw : Window L r n)
    (hs : Disjoint S (a.state 0)) (ho : Overlap S r A) (hA : 0 ≤ A) (hv : Bounded v)
    (h1 : T ≤ t) (h2 : t ≤ 2*T) :
    a.charge S T v ≤ mode S v + a.provision S k r n T A +
        p*T*a.testCost (4*T) v t / 4 + 2*faults S (a.state t) (a.pipe 0 t) r n := by
  have he : t ≤ 4*T := by omega
  have hq := ha.prefix he
  obtain ⟨l,hl⟩ := ht.scales
  have hm := ho.cut hA hw (ha.pull_test he hv) ht.length hl
    (fun i hi => hq.packet (disjoint_left.mp hs hi)) hq.forward hq.backward
  have hc := ha.broad ht hw hs h1 he
  have hf := ha.pull_mass he hv
  rw [charge,a.cut he,← mulVec_mulVec]
  apply (add_le_add_left (div_le_div_of_nonneg_right (ha.midpoint S h2) (by norm_num)) _).trans
  apply hm.trans
  unfold mode provision testCost
  have hh := ht.enough
  have h0 := fee_pos
  have hd := dirichlet_pos (a.state t) (a.pull (4*T) v t)
  gcongr

end Track
end Dyson.Core.Pass
