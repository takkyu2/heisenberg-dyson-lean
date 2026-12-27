module
public import Dyson.Core.Bins.Decode

@[expose] public section
noncomputable section
namespace Dyson.Core.Bins
open Finset Matrix Function Filter Topology Layer Boundary Process Switches Ledger Sweeps Refresh Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {w : ι → Edge L}

open Located
variable {R r : ℕ} {a b : Point}

abbrev Cells (R : ℕ) := ↥(cube 0 R)
abbrev Window (R : ℕ) := Cells R × Fin 3

instance (R : ℕ) : Nonempty (Cells R) := ⟨⟨0,mem_cube.mpr (fun _ => by simp)⟩⟩
def place (u : Window R) : Bond := (u.1.1,u.2)
def edge (R : ℕ) (i : Site L) (u : Window R) : Edge L := spot i (place u)
def unit (j : Fin 3) : Point := Pi.single j 1
def roof (u : Window R) := u.1.1 + unit u.2

theorem proj_unit (j : Fin 3) : proj L (unit j) = unitStep L j :=
  Reach.proj_axis ((0:Site L),j)

theorem unit_near (j : Fin 3) : near 0 (unit j) 1 := by
  intro k
  by_cases h : k=j <;> simp [unit,h]

theorem roof_near (u : Window R) : near 0 (roof u) (R+1) :=
  shift_in (mem_cube.mp u.1.2) (unit_near u.2)

theorem roof_spec (i : Site L) (u : Window R) :
    locate i (roof u) = tip (edge R i u) := by
  simp [locate,tip,edge,place,spot,roof,proj_unit,add_assoc]

theorem inj (hL : 2*(R+1)<L) (i : Site L) {u v : Point}
    (hu : near 0 u (R+1)) (hv : near 0 v (R+1)) :
    locate i u = locate i v ↔ u=v := by
  rw [locate,locate,add_right_inj]
  exact (proj_inj hL _).eq_iff (mem_cube.mpr hu) (mem_cube.mpr hv)

theorem inject (hL : 2*(R+1)<L) (i : Site L) : Injective (edge R i) := by
  intro u v he
  have hy : u.2 = v.2 := congrArg (fun x : Edge L => x.2) he
  have hz : locate i u.1.1 = locate i v.1.1 := congrArg Prod.fst he
  exact Prod.ext (Subtype.ext ((inj hL i ((mem_cube.mp u.1.2).mono (by omega))
    ((mem_cube.mp v.1.2).mono (by omega))).mp hz)) hy

theorem visible (ha : near 0 a r) (hr : r+1≤R) (he : Touch (locate i a) e) :
    e ∈ Set.range (edge R i) := by
  rcases he with he|he
  · exact ⟨(⟨a,mem_cube.mpr (ha.mono (by omega))⟩,e.2),Prod.ext he rfl⟩
  have hh : near 0 (a-unit e.2) R := by
    intro j
    have h₁ := ha j
    have h₂ := unit_near e.2 j
    simp only [Pi.sub_apply,Pi.zero_apply] at *;omega
  have ht : locate i (a-unit e.2) = e.1 := by
    rw [locate,map_sub,proj_unit,← add_sub_assoc,← show locate i a = i+proj L a from rfl,
      he,tip,add_sub_cancel_right]
  exact ⟨(⟨_,mem_cube.mpr hh⟩,e.2),Prod.ext ht rfl⟩

def change (u : Window R) (b : Bool) (v : Point) : Point :=
  if b then (if v=u.1.1 then unit u.2 else 0) - (if v=roof u then unit u.2 else 0) else 0

theorem change_spec (hL : 2*(R+1)<L) (u : Window R) (b : Bool) (ha : near 0 a (R+1)) :
    change u b a = Reach.addend (edge R i u,b) (locate i a) := by
  have h₁ : locate i a = (edge R i u).1 ↔ a=u.1.1 :=
    inj hL i ha ((mem_cube.mp u.1.2).mono (by omega))
  have h₂ : locate i a = tip (edge R i u) ↔ a=roof u := by
    rw [← roof_spec];exact inj hL i ha (roof_near u)
  simp only [change,Reach.addend,h₁,h₂];rfl

end Dyson.Core.Bins
