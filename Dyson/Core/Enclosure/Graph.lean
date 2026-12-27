module
public import Dyson.Core.Enclosure.High

@[expose] public section
noncomputable section
namespace Dyson.Core.Enclosure
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Extension (site place row radius bill Band)
open Islands (wall)
open Watch (mask)
open Bridge (carry Program)
open Refresh (logbook)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {i o : M.Grid} {D : Finset M.Grid}
variable {b₀ : ℝ}
open Bridge (tariff blockSize openFloor shortTime short_unit open_pos)
open Islands (allowance clean)
variable {ρ : ℝ}
variable {τ : ℝ} {u : Point}

abbrev Graph := Finset (Point × Point)

def edge (u v : Point) : Pointed.Field :=
  Probe.trans u (Probe.prob ahead (v-u))

def network (r : ℕ) (τ : ℝ) (a : Root M) : Graph :=
  ((cube 0 r) ×ˢ (cube 0 r)).filter fun e => τ ≤ edge e.1 e.2 M a

def Link (G : Graph) := Relation.EqvGen (fun u v => (u,v) ∈ G)

def indicator (a : Root M) (r : ℕ) (G : Graph) (u : Point) (b : Root M) :=
  Ledger.one (∃ w ∈ cube 0 r, a.i+proj M.L w = b.i ∧ Link G u w)

theorem binary (a : Root M) (r : ℕ) (G : Graph) (u : Point) :
    Binary (indicator a r G u) := by
  intro x y
  unfold indicator Ledger.one
  split_ifs <;> norm_num

theorem eval (a : Root M) (hL : 2*r < M.L) (G : Graph) (u : Point) (hv : near 0 v r) :
    indicator a r G u (a.shift v) = Ledger.one (Link G u v) := by
  apply congrArg Ledger.one;apply propext
  constructor
  · rintro ⟨w,hw,he,ht⟩
    have h : w = v := proj_inj hL 0 hw (mem_cube.mpr hv) (add_left_cancel he)
    exact h ▸ ht
  intro h;exact ⟨v,mem_cube.mpr hv,rfl,h⟩

theorem tied (a : Root M) (hL : 2*r < M.L) (u : Point)
    (hv : near 0 v r) (hw : near 0 w r) (he : τ ≤ edge v w M a) :
    indicator a r (network r τ a) u (a.shift v) =
    indicator a r (network r τ a) u (a.shift w) := by
  have hp : Link (network r τ a) v w := Relation.EqvGen.rel _ _ (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_cube.mpr hv,mem_cube.mpr hw⟩,he⟩)
  rw [eval a hL _ _ hv,eval a hL _ _ hw]
  apply congrArg Ledger.one;apply propext
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hp,fun h => Relation.EqvGen.trans _ _ _ h
    (Relation.EqvGen.symm _ _ hp)⟩

theorem equal_implies {G : Graph} (a : Root M) (hL : 2*r < M.L)
    (hu : near 0 u r) (hv : near 0 v r)
    (he : indicator a r G u (a.shift u) = indicator a r G u (a.shift v)) :
    Link G u v := by
  rw [eval a hL _ _ hu,eval a hL _ _ hv] at he
  by_contra h
  have ht : Link G u u := Relation.EqvGen.refl _
  simp [Ledger.one,h,ht] at he

def long (R : ℕ) (a : Root M) := M.Fresh fun y => Ledger.one (a.D y ∉ cube 0 R)

def minor (τ : ℝ) (a : Root M) (w : Point) (y : M.Tape) :=
  if Probe.prob ahead w M a < τ then Ledger.one (a.D y = w) else 0

theorem minor_le (hτ : 0 < τ) (a : Root M) (w : Point) :
    M.Fresh (minor τ a w) ≤ τ := by
  unfold minor
  by_cases h : Probe.prob ahead w M a < τ
  · simp only [h,ite_true];exact h.le
  simp only [h,ite_false,Avg.const];exact hτ.le

theorem eq_sq (x y : Prop) : (Ledger.one x - Ledger.one y)^2 ≤ 1 := by
  unfold Ledger.one;split_ifs <;> norm_num

theorem row_le (a : Root M) (hL : 2*N < M.L) (u : Point)
    (hv : near 0 v r) (hr : r+R ≤ N) (hτ : 0 < τ) :
    row (indicator a N (network N τ a) u) (a.shift v) ≤
      long R (a.shift v) + vol R * τ := by
  let b := a.shift v
  let F := indicator a N (network N τ a) u
  have hm (y : M.Tape) :
      (F (b.arrive y) - F b)^2 ≤ Ledger.one (b.D y ∉ cube 0 R) +
        ∑ w ∈ cube 0 R, minor τ b w y := by
    have hn (w : Point) : 0 ≤ minor τ b w y := by
      unfold minor;split;exact Ledger.one_nn _;exact le_rfl
    by_cases hw : b.D y ∈ cube 0 R
    · rw [Ledger.one,ite_eq_right (not_not.mpr hw),zero_add]
      by_cases ht : Probe.prob ahead (b.D y) M b < τ
      · apply le_trans _ (single_le_sum (fun w _ => hn w) hw)
        rw [minor,ite_eq_left ht,Ledger.one,ite_eq_left rfl]
        exact eq_sq ..
      have he : τ ≤ edge v (v+b.D y) M a := by
        rw [edge,add_sub_cancel_left];exact le_of_not_gt ht
      have hh := tied a hL u (hv.mono (by omega))
        ((shift_in hv (mem_cube.mp hw)).mono hr) he
      rw [Root.arrive_eq]
      change (F ((a.shift v).shift (b.D y)) - F (a.shift v))^2 ≤ _
      rw [Root.shift_shift,show F (a.shift v) = _ from hh,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun w _ => hn w
    rw [Ledger.one,ite_eq_left hw]
    exact (eq_sq ..).trans (le_add_of_nonneg_right (sum_nonneg fun w _ => hn w))
  refine (M.Fresh.mono hm).trans ?_
  rw [Avg.add,Avg.sum]
  exact add_le_add le_rfl ((sum_le_sum (s:=cube 0 R) (fun i _ => minor_le hτ b i)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_real]))

end Dyson.Core.Enclosure
