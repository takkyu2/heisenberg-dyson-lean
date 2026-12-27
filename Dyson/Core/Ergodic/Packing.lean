module
public import Dyson.Core.Ergodic.Cost

@[expose] public section
noncomputable section
namespace Dyson.Core.Ergodic
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]
variable {X : Type} [Fintype X] {p : X × Y → Site L} {A B d N : ℕ}

variable [NeZero N] [NeZero B] [NeZero d]

def steps (d B : ℕ) [NeZero B] (y : Site B) : Point := fun i => (d:ℤ)*(y i).val
def anchor (B d : ℕ) [NeZero B] [NeZero d] (x : Site N) : Site (N*(B*d)) := tile N (B*d) (x,0)

theorem nested (x : Site N) (y : Site B) :
    anchor B d x + proj (N*(B*d)) (steps d B y) = tile N (B*d) (x,tile B d (y,0)) := by
  funext i
  simp only [anchor,tile_apply,indexLine_val,Pi.add_apply,Pi.zero_apply,ZMod.val_zero,
    zero_add,proj,AddMonoidHom.coe_mk,ZeroHom.coe_mk,steps]
  have hh : d*(y i).val < B*d := by
    rw [mul_comm B]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos d)
  rw [ZMod.val_natCast_of_lt hh]
  push_cast;ring

theorem grid (N B d : ℕ) [NeZero N] [NeZero B] [NeZero d] :
    Injective (lattice (X:=Site N) (anchor B d) (steps d B)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  change anchor B d x + proj _ (steps d B y) = anchor B d x' + proj _ (steps d B y') at h
  rw [nested,nested] at h
  have he := (tile N (B*d)).injective h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.fst ((tile B d).injective (congrArg Prod.snd he))
  exact Prod.ext h1 h2

theorem grid_of (hl : L = N*(B*d)) :
    ∃ x : Site N → Site L, Injective (lattice x (steps d B)) ∧
      L^3 = Fintype.card (Site N × Site B)*d^3 := by
  subst L
  refine ⟨anchor B d,grid N B d,?_⟩
  rw [Fintype.card_prod,volume,volume];ring

theorem pick (n : ℕ) (B d : ℕ) [NeZero B] [NeZero d] :
    ∃ j ≥ n, side j = side n * (B*d) := by
  have he := Nat.le_mul_of_pos_right (side n) (NeZero.pos (B*d))
  obtain ⟨j,hj⟩ := (side_range _).mpr ⟨(side_ge n).trans he,(side_even n).mul_right _⟩
  rw [← hj] at he
  exact ⟨j,by unfold side at he;omega,hj⟩

theorem frequent (N B : ℕ) [NeZero N] [NeZero B] :
    0 < (Fintype.card (Site N × Site B):ℝ) := by
  rw [Fintype.card_prod,volume,volume,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  exact mul_pos (volume_pos _) (volume_pos _)

end Dyson.Core.Ergodic
