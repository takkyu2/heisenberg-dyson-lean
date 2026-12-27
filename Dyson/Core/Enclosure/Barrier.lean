module
public import Dyson.Core.Enclosure.Green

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

open Islands (approaching allowance)

def zone (m k : ℕ) (a : Root M) (i : M.Grid) :=
  ∃ v, approaching (mask a (wall m k)) v ∧ a.i + proj M.L v = i

def part (m k : ℕ) (a : Root M) (F : Root M → ℝ) :=
  univ.filter fun i => i ∉ a.B ∧ zone m k a i ∧ site F a i ≠ F (Extension.stop m k a)

theorem mem_part : i ∈ part m k a F ↔
    i ∉ a.B ∧ zone m k a i ∧ site F a i ≠ F (Extension.stop m k a) := by simp [part]

theorem inside (ha : Band m k j a) (hi : i ∈ part m k a F) :
    Near a.i i (2*Extension.radius m j+1) := by
  obtain ⟨v,hv,he⟩ := (mem_part.mp hi).2.1
  exact near_iff.mpr ⟨_,hv.nearby (Islands.room ha),he⟩

def Binary (F : Root M → ℝ) := ∀ a b, F a ≠ F b → 1 ≤ (F a - F b)^2

theorem boundary (hb : Booked s m k M) (ha : Band m k j a)
    (hf : Binary F) (hi : i ∈ part m k a F) :
    M.Fresh (fun y => Ledger.one (Refresh.jump a.x a.B y i ∉ part m k a F)) ≤
      row F (place a i) + 10*allowance s m j F a^2 := by
  let c := F (Extension.stop m k a)
  let g := fun z => (site F a z - c)^2
  let S := mask a (wall m k)
  let H (w : Point) := Ledger.one (¬Walk (opp S) 0 w)*g (a.i + proj M.L w)
  obtain ⟨h₀,⟨v,hv,he⟩,hne⟩ := mem_part.mp hi
  have hh (w) : H w ≤ g (a.i + proj M.L w) :=
    mul_le_of_le_one_left (sq_nonneg _) (Ledger.one_le _)
  have hz (w) (hw : Walk (opp S) 0 w) : H w ≤ 0 := by simp [H,Ledger.one,hw]
  have ht := Islands.contact M.hL M.hp (by positivity : 0 ≤ 10*allowance s m j F a ^ 2)
    (Ledger.dates_fresh M.n (l:=Sweeps.sweep M.L) (nodup_toList _))
    (by simp [logbook,Refresh.weave]) Prod.snd hv (he ▸ h₀) (Islands.access hb ha F) hh hz
  rw [he] at ht
  have hu : M.Fresh (fun y => H (v+Reach.D a.x a.B i y)) ≤ 10*allowance s m j F a^2 := ht
  apply le_trans _ (add_le_add (le_refl _) hu)
  rw [Extension.row,← Avg.add]
  apply M.Fresh.mono;intro y
  let o := Refresh.jump a.x a.B y i
  let u := v+Reach.D a.x a.B i y
  have ho : a.i + proj M.L u = o := by
    rw [show u = _+_ from rfl,map_add,← add_assoc,he,Reach.dest M.hL]
  change Ledger.one (o ∉ part m k a F) ≤ (site F a o-site F a i)^2 + H u
  have hp : 0 ≤ H u := mul_nonneg (Ledger.one_nn _) (sq_nonneg _)
  rw [Ledger.one]
  split
  next hout =>
    by_cases hc : site F a o = c
    · exact (hf _ _ (show site F a o ≠ site F a i from hc ▸ Ne.symm hne)).trans
        (le_add_of_nonneg_right hp)
    have hw : ¬Walk (opp S) 0 u := by
      intro h
      exact hout (mem_part.mpr ⟨fun h' => h₀ ((Refresh.mem_jump a.closed _ _).mp h'),
        ⟨u,Or.inr (Or.inl h),ho⟩,hc⟩)
    rw [show H u = g o by simp [H,Ledger.one,hw,ho]]
    exact (hf _ _ hc).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact add_nonneg (sq_nonneg _) hp

end Dyson.Core.Enclosure
