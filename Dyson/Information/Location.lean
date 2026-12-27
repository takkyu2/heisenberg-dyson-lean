module
public import Dyson.Information.Limit

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def pick (L : ℕ) [NeZero L] : Avg (Site L) where
  op := {
    toFun f := (∑ i, f i)/vol L
    map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,add_div]
    map_smul' t f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum,
      mul_div_assoc] }
  increasing hf := div_le_div_of_nonneg_right (sum_le_sum fun i _ => hf i) (vol_pos _).le
  normalized c := by
    change (∑ _ : Site L, c) / vol L = c
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (vol_pos L).ne'

theorem pick_eq (f : Site L → ℝ) : pick L f = (∑ i, f i) / vol L := rfl

theorem pick_exchange (ν : Avg α) (f : Site L → α → ℝ) :
    pick L (fun i => ν (f i)) = ν (fun a => pick L (fun i => f i a)) := by
  simp only [pick_eq,Avg.div,Avg.sum]

abbrev Trial (L : ℕ) := Site L × Play L

def sample (g : Grid L s) (hh : 0 ≤ h) := (pick L).bind (fun _ => g.lot hh)
def prior (g : Grid L s) := (pick L).bind (fun _ => g.p.run g.n)
def mark (a : Trial L) := Labels.seen a.1 a.2.2
def pay (g : Grid L s) (z : ℝ) (a : Trial L) := charged g z a.1 a.2
def half (g : Grid L s) (f : Family L) (a : Trial L) := f a.1 (before g.n a.2.1)
def plain (f : Family L) (a : Site L × Story L) := f a.1 a.2

variable (g : Grid L s) (hh : 0 ≤ h)

theorem open_sample (f : Trial L → ℝ) :
    sample g hh f = pick L (fun i => g.lot hh (fun a => f (i,a))) := rfl

theorem load_eq : sample g hh mark = load g.p (g.n+g.n) hh := by
  rw [open_sample,pick_exchange]
  simp only [pick_eq,mark,Avg.div];rfl

theorem prior_eq (f : Family L) :
    prior g (plain f) = payout (g.p.run g.n) f / vol L := by
  change pick L (fun i => g.p.run g.n (f i)) = _
  rw [pick_eq,payout,Avg.sum]

theorem sample_eq (f : Family L) :
    sample g hh (half g f) = payout (paintLaw g.p (g.n+g.n) h)
      (fun i r => f i (before g.n r)) / vol L := by
  rw [open_sample,pick_exchange]
  simp only [half,pick_eq,Avg.div,Grid.lot,play_eq,Labels.draw_const]
  rfl

theorem half_free (f : Family L) :
    payout (g.p.run (g.n+g.n)) (fun i r => f i (before g.n r)) / vol L = prior g (plain f) := by
  rw [prior_eq,payout,payout,Mesh.join]
  congr 1
  apply same
  intro r hr
  refine Eq.trans ?_ (Avg.const (g.p.run g.n) (∑ i, f i r))
  apply same
  intro w _
  rw [before,← hr,List.take_left]

theorem record_take (B : Finset (Site L)) (n : ℕ) (r : Story L) :
    before n (record B r) = record B (before n r) := by
  unfold before
  induction n generalizing r B with
  | zero => simp [record]
  | succ n ih => cases r <;> simp [record,ih]

end Dyson.Information
