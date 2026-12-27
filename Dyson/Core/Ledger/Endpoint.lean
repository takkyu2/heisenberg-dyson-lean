module
public import Dyson.Core.Ledger.Path

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}
variable [NeZero k] {u : Sheet (Edge L) (k*m)} {b : Fin k} {v : Point}

def missed (v : Point) (r : Room L k) :=
  one (r.1 (proj L v) ≠ proj L (scout (heard r.2) v k))

def err (s : ℝ) (k : ℕ) := (4*s*Fintype.card Watch)^2 / (k:ℝ)

theorem trial_bound [NeZero m] (hh : 0 ≤ h) (hp : s/(↑(k*m:ℕ):ℝ) ∈ Set.Icc (0:ℝ) 1)
    (v : Point) :
    meshMean day (L:=L) s h (k*m)
      (fun u => missed (k:=k) v (endMap day u,record u)) ≤ err s k := by
  rw [mesh]
  have hw := valid L (k*m) hh hp
  let X (b : Fin k) (u : Sheet (Edge L) (k*m)) := proj L (scout (heard (record u)) v b.val)
  let F (b : Fin k) (u : Sheet (Edge L) (k*m)) :=
    one (Jam (monitor (X b u)) b u)
  apply le_trans (hw.mono (g:=fun u => ∑ b, F b u) ?_)
  · rw [E_sum]
    apply (sum_le_sum (s:=univ) fun b _ =>
      hw.bin_pair b (fragment_blind b v) monitor).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,err,Nat.cast_mul]
    apply le_of_eq
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    field_simp
  intro u
  apply union_one
  intro hu
  by_contra! ha
  exact hu (follow v fun b => ha b (mem_univ _))

theorem endpoint (hs : 0 ≤ s) (hh : 0 ≤ h) (k : ℕ) [NeZero k] (v : Point) :
    clock s h (missed (L:=L) (k:=k) v) ≤ err s k := by
  apply le_of_tendsto ((planned L).clock_limit hs h _)
  filter_upwards [fine (k:=k) hs] with m hm
  have : NeZero m := ⟨hm.1.ne'⟩
  exact trial_bound hh ⟨hm.2.1,hm.2.2.trans (by norm_num)⟩ _

theorem ray_shift (x v : Point) (a : Arm) : ray (x+v) a 1 = x + ray v a 1 := by
  funext i
  by_cases hi : i=a.1
  · subst i
    cases hb : a.2 <;> simp [ray,hb];all_goals omega
  simp [ray,hi]

def translate (x : Point) (P : Alert k) : Alert k := fun b e => P b (x+e.1,e.2)

theorem move_shift (x v : Point) (P : Bond → Prop) :
    move P (x+v) = x + move (fun e => P (x+e.1,e.2)) v := by
  have he (a : Arm) :
      nearEdge (x+v) a = (x+(nearEdge v a).1,(nearEdge v a).2) := by
    cases hb : a.2 <;> simp [nearEdge,hb,ray_shift]
  simp only [move,he]
  split
  · exact ray_shift _ _ _
  rfl

theorem scout_shift (x v : Point) (P : Alert k) (j : ℕ) :
    scout P (x+v) j = x + scout (translate x P) v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scout,scout]
    split
    · rw [ih,move_shift];rfl
    rfl

end Dyson.Core.Ledger
