module
public import Dyson.Core.Sweeps.Degree

/-! One sweep as a concrete finite trial. Every bit has its
own coordinate and its own revelation rule. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports Dyson.Core.Geometry
open scoped Classical

structure Batch (L : ℕ) [NeZero L] where
  Ω : Type
  [fin : Fintype Ω]
  trial : Trial (Site L) Ω
  core : Finset (Site L) → Ω → M (Site L)
  marks : Ω → ℕ
  high : Ω → M (Site L)

attribute [instance] Batch.fin

variable {L : ℕ} [NeZero L] {p : ℝ}

namespace Batch

def blank (L : ℕ) [NeZero L] : Batch L where
  Ω := Unit
  trial := sealPins ∅
  core _ _ := 1
  marks _ := 0
  high _ := 1

def prepend (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) (a : Batch L) : Batch L where
  Ω := Bool × a.Ω
  trial := (Trial.swap e.1 (tip e) hp).seq a.trial
  core B r := pick p e.1 (tip e) B r.1 *
    a.core ((Trial.swap e.1 (tip e) hp).next B r.1) r.2
  marks r := fired r.1 + a.marks r.2
  high r := premium e p r.1 * a.high r.2

structure Works (p : ℝ) (l : List (Edge L)) (a : Batch L) : Prop where
  env : Envelope a.trial a.core
  amp : ∀ B r, Amplify (a.core B r) (a.high r)
  upper : MLimit a.trial a.high (traffic l p)
  rare : limitAt a.trial (fun r => a.marks r) (l.length*(4*p))
  still : ∀ B r, a.marks r = 0 → a.trial.next B r = B ∧ a.core B r = calm p B l

theorem blank_ok (L : ℕ) [NeZero L] (p : ℝ) : Works p [] (blank L) where
  env := seal_env _
  amp _ _ := Amplify.one _
  upper := by rw [show traffic ([] : List (Edge L)) p = 1 by simp [traffic]]; exact MLimit.one _
  rare := by
    simp only [blank,List.length_nil,Nat.cast_zero,zero_mul]
    exact limitAt.const _ _
  still B r _ := by simp [blank,Trial.next,sealPins,stop,Exposure.image,calm]

theorem Works.cons {l : List (Edge L)} {a : Batch L} (h : Works p l a)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) : Works p (e::l) (prepend hp e a) where
  env := (pick_env hp _ _).seq h.env
  amp B r := (amplify_pick _ _ _ hp).mul (h.amp _ _)
  upper := by
    have he : traffic (e::l) p = band e (10*p) * traffic l p := by simp [traffic]
    rw [he]
    exact (premium_limit e hp).mul h.upper
      (fun r => (amplify_pick e ∅ r hp).major.top) (traffic_pos _ hp.1).top
  rare := by
    have he := ((fired_bound e.1 (tip e) hp).left a.trial).add
      (h.rare.right (Trial.swap e.1 (tip e) hp))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (4*p)]
    simpa only [prepend,Nat.cast_add] using! he
  still B r hr := by
    rcases r with ⟨u,v⟩
    obtain ⟨hu,hv⟩ := Nat.add_eq_zero_iff.mp (show fired u + a.marks v = 0 from hr)
    have hf : u = false := by cases u <;> simp_all [fired]
    subst u
    obtain ⟨h1,h2⟩ := h.still B v hv
    have ht : (Trial.swap e.1 (tip e) hp).next B false = B := by
      simp [Trial.swap,Trial.next,Trial.bit,toss,move,Exposure.image]
    have hs : Exposure.image ((Trial.swap e.1 (tip e) hp).wire false) B = B := ht
    constructor
    · change Exposure.image (Exposure.follow ((Trial.swap e.1 (tip e) hp).wire false)
        (a.trial.wire v)) B = B
      rw [image_follow,hs]
      exact h1
    · simp only [prepend,ht,h2,calm,List.map_cons,List.prod_cons,quiet]

def run (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) : Batch L :=
  l.foldr (prepend hp) (blank L)

theorem run_ok (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    Works p l (run hp l) := by
  induction l with
  | nil => exact blank_ok _ _
  | cons e l ih => exact ih.cons hp _

theorem Works.transitions {a : Batch L} (h : Works p (sweep L) a)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (B : Finset (Site L)) (r : a.Ω) :
    Transition p (debit L p (a.marks r)) B (a.trial.next B r) (a.core B r) :=
  transition hp hp' (h.env.flow B r) (h.still B r)

theorem Works.debit_limit {a : Batch L} (h : Works p (sweep L) a) (hp : 0 ≤ p) :
    limitAt a.trial (fun r => debit L p (a.marks r)) (8*size L^2*p^2) := by
  have he := (limitAt.const a.trial (4*size L^2*p^2)).add
    (h.rare.scale (mul_nonneg hp (size_pos L)))
  rw [sweep_size,show 4*size L^2*p^2+p*size L*(size L*(4*p)) =
    8*size L^2*p^2 by ring] at he
  exact he

end Batch
end Dyson.Core.Sweeps
