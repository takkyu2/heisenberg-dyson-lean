module
public import Dyson.Core.Watch.Simultaneous

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r R d : ℕ} [NeZero L] [NeZero k] {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {φ : Filter Model}
variable {i : Site L} {a v : Point} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {e : Edge L} {g : Edge L × Bool} {x y : Page L n}
attribute [local irreducible] Geometry.ball

def headAt (k : ℕ) (l : Strip L) := l.take (rounds L k).length
def suffix (k : ℕ) (l : Strip L) := l.drop (rounds L k).length

theorem split_parts {t w : Strip L} (he : edges t = rounds L k) :
    headAt k (t++w) = t ∧ suffix k (t++w) = w := by
  have hl : (rounds L k).length = t.length := by rw [← he,edges,List.length_map]
  simp [headAt,suffix,hl]

def days (L : ℕ) [NeZero L] (I : List (Fin n)) :=
  I.flatMap fun i => (sweep L).map (Prod.mk i)

theorem calendar (I : List (Fin n)) :
    edges (weave Prod.snd x (days L I)) = rounds L I.length := by
  induction I with
  | nil => simp [edges,weave,days,rounds]
  | cons i I ih =>
    rw [List.length_cons,add_comm,round_add,rounds,rounds,List.nil_append,← ih]
    simp [edges,weave,days,List.map_map,Function.comp_def]

theorem start (x : Page L n) (hm : m ≤ n) : headAt m (logbook x) =
    weave Prod.snd x (days L ((List.finRange n).take m)) := by
  let I := List.finRange n
  have he := calendar (x:=x) (I.take m)
  rw [List.length_take,show I.length=n by simp [I],min_eq_left hm] at he
  have ht : logbook x = weave Prod.snd x (days L (I.take m)) ++
      weave Prod.snd x (days L (I.drop m)) := by
    change weave Prod.snd x (days L I) = _
    conv_lhs => rw [← I.take_append_drop m]
    simp only [weave,days,List.flatMap_append,List.map_append]
  rw [ht]
  have hl : (rounds L m).length = (weave Prod.snd x (days L (I.take m))).length := by
    rw [← he,edges,List.length_map]
  simp [headAt,hl,I]

theorem mem_dates (a : Fin n × Edge L) : a ∈ days L ((List.finRange n).take m) ↔
    a.1.val < m := by
  have hi (j : Fin n) : j ∈ (List.finRange n).take m ↔ j.val < m := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨v,hv,rfl⟩
      simp at hv ⊢
      omega
    intro hj
    refine ⟨j.val,by simp [hj],?_⟩
    simp
  rcases a with ⟨j,e⟩
  simp [days,List.mem_flatMap,hi,sweep]

theorem begin_eq (hk : k ∣ n) (j : Fin n) : bin k j = 0 ↔ j.val < n/k := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => by rw [he] at j; exact Fin.elim0 j)
  have hg := Nat.div_pos (Nat.le_of_dvd hn hk) (NeZero.pos _)
  rw [Fin.ext_iff,bin_eq j hk,Fin.val_zero,Nat.div_eq_zero_iff_lt hg]

theorem still_iff (l : Strip L) : still i l ↔
    ∀ g ∈ l, i=g.1.1 ∨ i=tip g.1 → g.2 ≠ true := by
  induction l with
  | nil => simp [still,noise,sumBits]
  | cons g l ih =>
    simp only [List.forall_mem_cons,← ih]
    have hh : noise i (g::l) = ends g.1 i * fired g.2 + noise i l := rfl
    rw [still,hh,ends_eq,still]
    have hn := noise_nonneg i l
    cases hb : g.2 <;> simp only [fired,Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,
      Nat.cast_one] <;> split_ifs <;> grind

theorem initial (x : Page L n) (hk : k ∣ n) (i : Site L) :
    still i (headAt (n/k) (logbook x)) ↔
      ∀ e : Edge L, (i=e.1 ∨ i=tip e) → ¬∃ j : Fin n, bin k j=0 ∧ x (j,e) := by
  rw [start x (Nat.div_le_self _ _),still_iff,weave]
  simp only [List.forall_mem_map,mem_dates,begin_eq hk]
  constructor
  · rintro h e he ⟨j,hj,hx⟩
    exact h (j,e) hj he hx
  intro h a ha he hx; exact h a.2 he ⟨a.1,ha,hx⟩

end Dyson.Core.Watch
