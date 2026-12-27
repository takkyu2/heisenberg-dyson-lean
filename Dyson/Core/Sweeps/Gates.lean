module
public import Dyson.Core.Ports.Reduction
public import Dyson.Core.Propagation

/-! The two primitives of the circuit are a set of deterministic
pins and a Bernoulli exchange. In the dominating kernel the pins
are removed, but every revealed exchange is retained. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports
open scoped Classical

variable {α : Type} [DecidableEq α] [Fintype α]

theorem stable_hold (P : Finset α) {F : Symbol (α ⊕ α)} (h : Stable F) :
    Stable (fun x => F (hold P x)) := by
  induction P using Finset.induction_on with
  | empty =>
    have he (x : α ⊕ α → ℂ) : hold ∅ x = x := by funext i; cases i <;> simp [hold]
    simpa only [he]
  | @insert i S _ ih =>
    simpa only [hold_insert,Complex.ofReal_one] using ih.real (.inr i) 1

def sealPins (P : Finset α) : Trial α Unit where
  wt _ := 1
  wire _ := stop P
  view _ := id
  fresh _ _ := Layer.deterministic (arrow (stop P)) (arrow_routing _)
  pos _ := zero_le_one
  total := by simp
  stable F hf := by
    have he (x : α ⊕ α → ℂ) : readout (stop P) x = hold P x := by
      funext i
      cases i with
      | inl _ => rfl
      | inr j => by_cases h : j ∈ P <;> simp [hold,stop,readout,clear,h]
    have hh : Exposure.transfer (fun _ : Unit => 1) (fun _ => stop P) F =
        fun x => F (hold P x) := by funext x; simp [Exposure.transfer,he]
    rw [hh]; exact stable_hold P hf
  seen _ _ := seen_refl _ _
  integrate _ _ := rfl

theorem seal_env (P : Finset α) : Envelope (sealPins P) (fun _ _ => 1) where
  flow B r := by simpa [Trial.next,Exposure.image,sealPins,stop] using Flow.one B
  fresh B r := by
    intro i j
    change arrow (stop P) i j ∈ _
    by_cases h : i = j
    · subst j; simp [arrow,stop,clear]; split <;> norm_num
    · simp [arrow,stop,h]
  viewed _ _ := rfl

def mixSwap (p : ℝ) (i j : α) : M α := blend p 1 (route (Equiv.swap i j))

def pick (p : ℝ) (i j : α) (B : Finset α) (r : Bool) : M α :=
  if Disjoint B {i,j} then mixSwap p i j else if r then route (Equiv.swap i j) else 1

variable {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (i j : α)

omit [Fintype α] in
theorem mix_transpose : (mixSwap p i j)ᵀ = mixSwap p i j := by
  simp only [mixSwap,blend,transpose_add,transpose_smul,transpose_one,route_transpose,Equiv.symm_swap]

omit [Fintype α] in
theorem pick_transpose (B : Finset α) (r : Bool) : (pick p i j B r)ᵀ = pick p i j B r := by
  unfold pick
  split_ifs <;> simp only [mix_transpose,route_transpose,Equiv.symm_swap,transpose_one]

theorem pick_eq (B : Finset α) (r : Bool) :
    ((Trial.swap i j hp).fresh B r).kernel = pick p i j B r := by
  have hi : route (1 : Equiv.Perm α) = 1 := by ext; simp [route,Matrix.one_apply]; rfl
  by_cases he : Disjoint B {i,j}
  · simp only [Trial.swap,Trial.bit,conditional,ite_eq_left he,mixedLayer,arrow_move,pick,mixSwap]
  · cases r <;> simp [Trial.swap,Trial.bit,conditional,he,pick,Layer.deterministic,toss,arrow_move,hi]

omit [Fintype α] in
theorem disj {B : Finset α} : Disjoint B {i,j} ↔ i ∉ B ∧ j ∉ B := by
  simp [disjoint_insert_right]

omit [Fintype α] in
theorem swap_free {B : Finset α} (h : Disjoint B {i,j}) (x : α) :
    Equiv.swap i j x ∈ B ↔ x ∈ B := by
  obtain ⟨hi,hj⟩ := (disj i j).mp h
  by_cases hx : x = i
  · simp [hx,hi,hj]
  by_cases hy : x = j
  · simp [hy,hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem pick_env : Envelope (Trial.swap i j hp) (pick p i j) where
  flow B r := by
    have hs : Submarkov (pick p i j B r) := by rw [← pick_eq hp]; exact Layer.submarkov _
    refine ⟨hs,by rw [pick_transpose]; exact hs,?_⟩
    intro x y h
    rw [Trial.next,end_image]
    by_cases hd : Disjoint B {i,j}
    · have hor : x = y ∨ Equiv.swap i j x = y := by
        by_contra! he
        simp [pick,hd,mixSwap,blend,route,he.1,he.2] at h
      have he : (Trial.swap i j hp).wire r |>.2.symm y ∈ B ↔ y ∈ B := by
        cases r <;> simp [Trial.swap,Trial.bit,toss,move,swap_free _ _ hd]
        rfl
      rw [he]
      rcases hor with rfl|rfl
      · rfl
      · exact (swap_free _ _ hd _).symm
    · cases r
      · simp [pick,hd,Matrix.one_apply] at h
        simp [Trial.swap,Trial.bit,toss,move,h]
        rfl
      · simp [pick,hd,route] at h
        simp [Trial.swap,Trial.bit,toss,move,← h]
  fresh B r := by rw [← pick_eq hp]; exact Below.refl (Layer.nonneg _)
  viewed B r := by
    by_cases hd : Disjoint B {i,j} <;> simp [pick,Trial.swap,Trial.bit,hide,hd]

end Dyson.Core.Sweeps
