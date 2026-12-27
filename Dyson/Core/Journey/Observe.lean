module
public import Dyson.Core.Journey.Record

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
variable [NeZero k] {f : ℝ → Pattern → ℝ}

def meter (t : Fin 3) (V₀ : Point → ℝ) (R : ℕ) (u : Pattern) (V : Signals k (Window R)) :=
  readLine t V₀ R (fun v => u.2 v.val) (listen k R u) V

theorem meter_local (t : Fin 3) (V₀ : Point → ℝ) (V : Signals k (Window R)) : Cyl (fun u => meter t V₀ R u V) := by
  have hl : Cyl (listen k R) := by
    let f (u : Pattern) (a : Fin k × Window R) := u.1 (place a.2,tick a.1)
    exact (family f fun _ => key _).comp (fun g => univ.filter fun a => g a)
  exact (family (fun (u : Pattern) (a : Cells R) => u.2 a.val) fun _ => mobile _).pair
    hl (fun a b => readLine t V₀ R a b V)

theorem reliable (t : Fin 3) (V₀ : Point → ℝ) (a : Root M) (y : M.Tape) (hk : k ∣ M.q) (hL : 2*(Bins.radius r+1)<M.L)
    (h : bad r k a.i a.x y ≠ 1) :
    meter t V₀ (Bins.radius r) (stamp a) (heard k (edge (Bins.radius r) a.i) y) = line t V₀ 0 (strip (a,y)) a.i := by
  by_cases hg : Spaced k (edge (Bins.radius r) a.i) a.x y ∧ Tight r a.i (amp a.x y) ∧
      Reach.right a.i a.x y < 2^r
  · rw [meter,listen_eq a hk]
    exact recorded t V₀ hL (hk.trans M.fine) hg.1 hg.2.1 hg.2.2 _
  exact False.elim (h (ite_eq_left hg))

def forecast (t : Fin 3) (V₀ : Point → ℝ) (k R : ℕ) [NeZero k] (s : ℝ) (f : ℝ → Pattern → ℝ) (u : Pattern) :=
   ∑ V : Signals k (Window R), chance s V * f (meter t V₀ R u V) u

theorem forecast_cyl (t : Fin 3) (V₀ : Point → ℝ) (hf : ∀ d, Cyl (f d)) (k R : ℕ) [NeZero k] (s : ℝ) :
    Cyl (forecast t V₀ k R s f) := by
  have he : Cyl (fun u => fun V : Signals k (Window R) => f (meter t V₀ R u V) u) :=
    family _ fun V => (meter_local t V₀ V).bind f hf
  exact he.comp fun F => ∑ V : Signals k (Window R), Bins.chance s V * F V


def observed (t : Fin 3) (V₀ : Point → ℝ) (f : ℝ → Pattern → ℝ) (a : Root M) :=
  M.Fresh fun y => f (line t V₀ 0 (strip (a,y)) a.i) (stamp a)

theorem meter_bound (t : Fin 3) (V₀ : Point → ℝ) (hC : 0 ≤ C) (hf : ∀ d u, |f d u| ≤ C)
    (hk : k ∣ M.q) (hL : 2*(Bins.radius r+1)<M.L) (s : ℝ) (a : Root M) :
    |observed t V₀ f a - forecast t V₀ k (Bins.radius r) s f (stamp a)| ≤
      2*C * M.Fresh (fun y => bad r k a.i a.x y) + C*mismatch k (Bins.radius r) s M := by
  let R := Bins.radius r
  let g (V : Signals k (Window R)) := f (meter t V₀ R (stamp a) V) (stamp a)
  let w := edge R a.i
  let P := M.Fresh (fun y => g (heard k w y))
  apply (abs_sub_le _ P _).trans
  refine add_le_add ?_ ?_
  · apply (M.Fresh.difference _ _).trans
    rw [← Avg.scale]
    refine M.Fresh.mono fun y => ?_
    by_cases hb : bad r k a.i a.x y = 1
    · rw [hb,mul_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hf _ _) (hf _ _))
    have he : g (heard k w y) = f (line t V₀ 0 (strip (a,y)) a.i) (stamp a) := by unfold g;rw [reliable t V₀ a y hk hL hb]
    rw [he,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Ledger.one_nn _)
  have he : P = ∑ V, Bins.mass M.p M.n V * g V := dice_scope _ _ (inject hL a.i) g
  rw [he]
  change |(∑ V, Bins.mass M.p M.n V * g V) - (∑ V, Bins.chance s V * g V)| ≤ _
  rw [← sum_sub_distrib,mismatch,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun V _ => ?_
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf _ _) (abs_nonneg _)

theorem error_bound (t : Fin 3) (V₀ : Point → ℝ) (hC : 0 ≤ C) (hf : ∀ d u, |f d u| ≤ C)
    (hk : k ∣ M.q) (hL : 2*(Bins.radius r+1)<M.L) (hs : M.temp=s) :
    dev (fun _ => observed t V₀ f) (fromPattern (forecast t V₀ k (Bins.radius r) s f)) M ≤
      2*C*(error s k (Fintype.card (Window (Bins.radius r))) + loss s r) +
      C*mismatch k (Bins.radius r) s M := by
  apply (M.pool.mono (meter_bound t V₀ hC hf hk hL s)).trans
  rw [Avg.add,Avg.scale,Avg.const]
  have he := exceptional M (hk.trans M.fine) r
  rw [hs] at he
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

theorem local_line (t : Fin 3) (V₀ : Point → ℝ) (H : Fine s φ) (hc : ∀ v, Cyl (f v)) (hC : 0 ≤ C)
    (hf : ∀ d u, |f d u| ≤ C) : Observable φ (fun _ => observed t V₀ f) := by
  intro ε he
  have h₁ := (loss_zero s).const_mul (2*C)
  rw [mul_zero] at h₁
  obtain ⟨r,hr⟩ := (h₁.eventually (gt_mem_nhds he)).exists
  let R := Bins.radius r
  have h₂ := ((error_zero s (Fintype.card (Window R))).add_const (loss s r)).const_mul (2*C)
  rw [zero_add] at h₂
  obtain ⟨k,hk,hk'⟩ := ((h₂.eventually (gt_mem_nhds hr)).and
    (eventually_gt_atTop 0)).exists
  have : NeZero k := ⟨hk'.ne'⟩
  have h₃ := ((H.mismatch k R).const_mul C).const_add
    (2*C*(error s k (Fintype.card (Window R))+loss s r))
  rw [mul_zero,add_zero] at h₃
  refine ⟨forecast t V₀ k R s f,forecast_cyl t V₀ hc _ _ _,?_⟩
  filter_upwards [H.bin k,H.side.eventually (eventually_gt_atTop (2*(R+1))),H.time,
    h₃.eventually (gt_mem_nhds hk)] with M hm hL ht hv
  exact (error_bound t V₀ hC hf hm hL ht).trans_lt hv

end Dyson.Core.Journey
