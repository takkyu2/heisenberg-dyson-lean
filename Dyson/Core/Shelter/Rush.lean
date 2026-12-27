module
public import Dyson.Core.Shelter.Island

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

def jumps (B : Finset (Site L)) : Strip L → Site L → ℕ
  | [], _ => 0
  | g::l, x => (if x = shove B g x then 0 else 1) + jumps (advance B g) l (shove B g x)

theorem jump_join (B : Finset (Site L)) (l u : Strip L) (x : Site L) :
    jumps B (l++u) x = jumps B l x + jumps (stopAt B l) u (drag B l x) := by
  induction l generalizing B x with
  | nil => simp [jumps,stopAt,drag]
  | cons g l ih => simp [jumps,ih,stopAt,drag,add_assoc]

def Fast (p : ℝ) (r : ℕ) (l : Strip L) :=
  ∀ x, Bridge.col (boostAt Set.univ p l) x < 2^r

theorem jump_count (hp : 0 ≤ p) (l : Strip L) (B : Finset (Site L)) (x : Site L) :
    (2:ℝ)^(jumps B l x) ≤ Bridge.col (boostAt Set.univ p l) (drag B l x) := by
  induction l using List.reverseRecOn with
  | nil => rw [jumps,pow_zero]; exact col_one (boost_major _ hp _) _
  | append_singleton l g ih =>
    rw [jump_join,jumps,jumps,add_zero,drag_append,drag,drag,one_mul,Equiv.Perm.mul_apply,Bridge.boost_append,
      show boostAt Set.univ p [g] = surcharge Set.univ p g by simp [boostAt]]
    split
    next he =>
      rw [← he,add_zero]
      exact ih.trans (col_grow (boost_major _ hp _) (surcharge_major _ hp _) _)
    next he =>
      have hh := (shove_cost (g:=g) (B:=stopAt B l) hp
        (Set.subset_univ (zone 0 (shove (stopAt B l) g (drag B l x)))) rfl he).1
      rw [pow_succ]
      exact (mul_le_mul ih hh (by norm_num) ((show 0 ≤ (2:ℝ)^(jumps B l x) by positivity).trans ih)).trans
        (col_step (boost_major _ hp _) (surcharge_major _ hp _) _ _)

def count (e : Edge L) (l : Strip L) :=
  (l.map fun g => if g.1 = e then fired g.2 else 0).sum

theorem count_bound (hp : 0 ≤ p) (l : Strip L) (e : Edge L) (x : Site L)
    (he : e.1 ≠ tip e) (hx : x = e.1 ∨ x = tip e) :
    (2:ℝ)^(count e l) ≤ Bridge.col (boostAt Set.univ p l) x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp only [count,List.map_nil,List.sum_nil,pow_zero]; exact col_one (boost_major _ hp _) _
  | append_singleton l g ih =>
    rw [Bridge.boost_append,show boostAt Set.univ p [g] = surcharge Set.univ p g by simp [boostAt],
      show count e (l++[g]) = count e l + (if g.1 = e then fired g.2 else 0) by simp [count]]
    have hi := (ih x hx).trans (col_grow (boost_major Set.univ hp l) (surcharge_major Set.univ hp g) x)
    rcases g with ⟨g,r⟩
    by_cases hg : g=e
    · subst g
      cases r
      · simpa [fired] using hi
      let y := Equiv.swap e.1 (tip e) x
      have hy : y = e.1 ∨ y = tip e := by rcases hx with rfl|rfl <;> simp [y]
      have hxy : y ≠ x := by rcases hx with rfl|rfl <;> simp [y,he,Ne.symm he]
      have hz : shove {e.1} (e,true) y = x := by simp [shove,Bridge.flip,y]
      have hh := (shove_cost (g:=(e,true)) (B:={e.1}) hp
        (Set.subset_univ (zone 0 x)) hz hxy).1
      simp only [↓reduceIte,fired,pow_succ]
      have ha := ih _ hy
      exact (mul_le_mul ha hh (by norm_num) ((show 0 ≤ (2:ℝ)^(count e l) by positivity).trans ha)).trans
        (col_step (boost_major _ hp _) (surcharge_major _ hp _) _ _)
    simpa only [hg,↓reduceIte,add_zero] using hi

theorem Fast.jumps (h : Fast p r l) (hp : 0 ≤ p) (B : Finset (Site L)) (x : Site L) :
    Shelter.jumps B l x ≤ r :=
  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((jump_count hp l B x).trans (h _).le)

theorem Fast.count (h : Fast p r l) (hL : 3 ≤ L) (hp : 0 ≤ p) (e : Edge L) :
    Shelter.count e l ≤ r :=
  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((count_bound hp l e e.1 (endpoints hL _) (Or.inl rfl)).trans (h _).le)

end Dyson.Core.Shelter
