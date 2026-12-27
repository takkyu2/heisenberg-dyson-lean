module
public import Dyson.Core.Relax.Heat

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


def Rapid (K : M α) (a b y : ℝ) (m : ℕ) :=
  ∀ n : ℕ, m ≤ n → Relaxing K (y/(n:ℝ)^2) (fall a n + b)

theorem parts (hn : 4 ≤ n) (hk : n^2 ≤ 2*k) :
    ∃ l t : ℕ, k = t+(l+l) ∧ (n:ℝ)^2 ≤ 16*l ∧ (n:ℝ)^2 ≤ 4*t := by
  have hv : 16 ≤ n^2 := by exact Nat.pow_le_pow_left hn 2
  refine ⟨n^2/8,k-2*(n^2/8),by omega,by exact_mod_cast (by omega : n^2 ≤ 16*(n^2/8)),
    by exact_mod_cast (by omega : n^2 ≤ 4*(k-2*(n^2/8)))⟩

variable {y : ℝ}

theorem decay (h : Drain K z) (ht : Submarkov Kᵀ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ y) (hm : 4 ≤ m) (hy : y ≤ (m:ℝ)^2)
    (he : exp (-(y/32)) ≤ b) (hv : 0 < v) (hs : 16 ≤ (1-z)*v^2)
    (hf : Rapid K a b y m) (hg : Rapid Kᵀ a b y m) :
    Decay K m a (16*b*v^3) v := by
  refine ⟨by omega,ha,by positivity,hv.le,?_⟩
  intro n hn k hk i j
  obtain ⟨l,t,rfl,hl,ht'⟩ := parts (hm.trans hn) hk
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu : y/(n:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (hy.trans (by gcongr))
  have hw : 0 ≤ fall a n := by unfold fall; positivity
  have h₁ := heat (hf n hn) (hg n hn) (by positivity) hu (by positivity) h.sub ht l
  have h₂ : exp (-(y/n^2/2)*l) ≤ b := by
    apply le_trans _ he
    apply exp_le_exp.mpr
    field_simp; nlinarith [mul_le_mul_of_nonneg_left hl hc]
  rw [pow_add]
  apply (relax_more h h₁ (by positivity) t i j).trans
  have hi := rate_exp h.live.2.le hv hs ht'
  have hj : exp ((z-1)*t) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [h.live.2]) (by positivity))
  calc
    _ ≤ fall a n*1 + 2*b*(8*v^3/(n+v)^3) := by
      rw [add_assoc,add_mul]
      gcongr
      linarith
    _ = _ := by unfold runoff fall;ring

end Dyson.Core.Relax
