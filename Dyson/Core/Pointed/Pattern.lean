module
public import Dyson.Core.Pointed.Corrector

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}

abbrev Pattern := Ω × (Point → Bool)
def move (v : Point) (u : Pattern) : Pattern :=
  (Process.shift v u.1,fun x => u.2 (v+x))

def stamp (a : Root M) : Pattern :=
  (Labels.atSite (Layer.endMap Ledger.day a.x,logs M.q a.x) a.i,
    fun v => decide (a.i+proj M.L v ∉ a.B))

theorem stamp_shift (a : Root M) (v : Point) :
    stamp (a.shift v) = move v (stamp a) := by
  apply Prod.ext
  · exact Labels.at_offset _ _ _
  funext u
  simp only [Root.shift,stamp,move,map_add,add_assoc]

def Cyl (G : Pattern → α) := ∃ (D : Finset Key) (T : Finset Point),
  ∀ u v : Pattern, (∀ i ∈ D, u.1 i = v.1 i) → (∀ i ∈ T, u.2 i = v.2 i) → G u = G v

variable {G : Pattern → α} {H : Pattern → β} {γ : Type}
theorem constant (a : α) : Cyl (fun _ => a) := ⟨∅,∅,fun _ _ _ _ => rfl⟩
theorem key (d : Key) : Cyl (fun u => u.1 d) :=
  ⟨{d},∅,fun _ _ h _ => h _ (mem_singleton_self _)⟩
theorem mobile (v : Point) : Cyl (fun u => u.2 v) :=
  ⟨∅,{v},fun _ _ _ h => h _ (mem_singleton_self _)⟩

theorem Cyl.comp (hg : Cyl G) (f : α → β) : Cyl (fun u => f (G u)) := by
  obtain ⟨D,T,h⟩ := hg;exact ⟨D,T,fun u v hu hv => congrArg f (h u v hu hv)⟩

theorem Cyl.pair (hg : Cyl G) (hh : Cyl H) (f : α → β → γ) :
    Cyl (fun u => f (G u) (H u)) := by
  obtain ⟨D,T,hg⟩ := hg
  obtain ⟨E,W,hh⟩ := hh
  refine ⟨D ∪ E,T ∪ W,fun u v hu hv => ?_⟩
  dsimp only
  rw [hg u v (fun i hi => hu i (mem_union_left _ hi)) (fun i hi => hv i (mem_union_left _ hi)),
    hh u v (fun i hi => hu i (mem_union_right _ hi)) (fun i hi => hv i (mem_union_right _ hi))]

theorem family (F : Pattern → ι → α) (h : ∀ i, Cyl (fun u => F u i)) : Cyl F := by
  choose D T hT using h
  refine ⟨univ.biUnion D,univ.biUnion T,fun u v hu hv => ?_⟩
  funext i
  exact hT i u v (fun k hk => hu k (mem_biUnion.mpr ⟨i,mem_univ _,hk⟩))
    (fun k hk => hv k (mem_biUnion.mpr ⟨i,mem_univ _,hk⟩))

theorem Cyl.shift (hg : Cyl G) (v : Point) : Cyl (fun u => G (move v u)) := by
  obtain ⟨D,T,h⟩ := hg
  refine ⟨D.image (fun i => ((v+i.1.1,i.1.2),i.2)), T.image (v+·), fun u w hu hw => ?_⟩
  exact h _ _ (fun i hi => hu _ (mem_image_of_mem _ hi)) (fun i hi => hw _ (mem_image_of_mem _ hi))

theorem Cyl.factor (hg : Cyl G) :
    ∃ T : Finset Point, ∃ f : Ω → (T → Bool) → α, OrbitLaw.Local f ∧
      (∀ u, G u = f u.1 fun i => u.2 i.val) ∧ (∀ ω b, ∃ u, f ω b = G u) := by
  obtain ⟨D,T,h⟩ := hg
  let read (b : T → Bool) (v : Point) := if hv : v ∈ T then b ⟨v,hv⟩ else false
  refine ⟨T,(fun ω b => G (ω,read b)),⟨D,fun u v hu => funext fun b =>
    h _ _ hu (fun _ _ => rfl)⟩,fun u => h _ _ (fun _ _ => rfl) ?_,fun ω b => ⟨_,rfl⟩⟩
  intro i hi;simp [read,hi]

theorem Cyl.finite (hg : Cyl G) : (Set.range G).Finite := by
  obtain ⟨T,f,hf,he,_⟩ := hg.factor
  obtain ⟨D,g,rfl⟩ := hf.generator
  refine (Set.finite_range (fun b : (D → Bool) × (T → Bool) => g b.1 b.2)).subset ?_
  rintro _ ⟨u,rfl⟩
  exact ⟨(restrictTo D u.1,fun i => u.2 i.val),(he _).symm⟩

theorem Cyl.bind (hg : Cyl G) (F : α → Pattern → β) (h : ∀ a, Cyl (F a)) :
    Cyl (fun u => F (G u) u) := by
  let t := hg.finite.toFinset
  let get (u : Pattern) : t := ⟨G u,by simp [t]⟩
  have he : Cyl get := by
    obtain ⟨D,T,hD⟩ := hg
    exact ⟨D,T,fun u v h k => Subtype.ext (hD u v h k)⟩
  exact he.pair (family (fun u (a : t) => F a.val u) fun _ => h _) (fun a y => y a)

theorem Cyl.bdd {G : Pattern → ℝ} (hg : Cyl G) : ∃ C > 0, ∀ u, |G u| ≤ C := by
  obtain ⟨C,hC⟩ := ((hg.comp abs).finite).bddAbove
  exact ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u => (hC (Set.mem_range_self u)).trans (le_max_left _ _)⟩

end Dyson.Core.Pointed
