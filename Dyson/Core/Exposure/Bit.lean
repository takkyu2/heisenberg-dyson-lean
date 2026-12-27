module
public import Dyson.Core.Exposure.Trial

/-! Primitive trials. A bit is revealed when it touches a tracked
label. Otherwise it is integrated with its original distribution. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Function Finset Matrix Network HalfPlane

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem read_move (σ : Equiv.Perm α) (x : α ⊕ α → ℂ) :
    readout (move σ) x = x ∘ Equiv.sumCongr (Equiv.refl α) σ := by
  funext i; cases i <;> simp [move,readout,clear]

omit [Fintype α] in
@[simp] theorem read_idle (x : α ⊕ α → ℂ) : readout (move 1) x = x := by
  funext i; cases i <;> simp [move,readout,clear]

omit [Fintype α] in
theorem read_stop (i : α) (x : α ⊕ α → ℂ) :
    readout (stop {i}) x = update x (.inr i) 1 := by
  funext j
  cases j <;> simp [readout,stop,clear,update_apply,ite_not]

def Trial.forced (σ : Equiv.Perm α) : Trial α Unit where
  wt _ := 1
  wire _ := move σ
  view _ := id
  fresh _ _ := Layer.deterministic (arrow (move σ)) (arrow_routing _)
  pos _ := zero_le_one
  total := by simp
  stable F h := by
    have he : transfer (fun _ : Unit => 1) (fun _ => move σ) F =
        fun x => F (x ∘ Equiv.sumCongr (Equiv.refl α) σ) := by
      funext x; simp [transfer,read_move]
    rw [he]; exact h.relabel _
  seen _ _ := seen_refl _ _
  integrate _ _ := rfl

def chance (p : ℝ) (r : Bool) : ℝ := if r then p else 1-p

def toss (g : Board α) (r : Bool) : Board α := if r then g else move 1

def hide (D B : Finset α) (r : Bool) := if Disjoint B D then false else r

def mixedLayer (g : Board α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : Linked 1 (arrow g)) :
    Layer α where
  average := coin p 1 (arrow g)
  kernel := blend p 1 (arrow g)
  prior := prior_coin hp routing_one (arrow_routing g)
  exact := coin_exact h p

def conditional (g : Board α) (D : Finset α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : Linked 1 (arrow g)) (B : Finset α) (r : Bool) : Layer α :=
  if Disjoint B D then mixedLayer g hp h
  else .deterministic (arrow (toss g r)) (arrow_routing _)

theorem bit_integral (g : Board α) (D : Finset α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : Linked 1 (arrow g)) :
    Integrates (chance p) (toss g) (hide D) (conditional g D hp h) := by
  intro B f
  by_cases he : Disjoint B D
  · have hi : arrow (move (1 : Equiv.Perm α)) = 1 := by
      rw [arrow_move]; change route (idle α).perm = _; rw [← wire_zero,wire_idle]
    simp [conditional,hide,mixedLayer,coin,chance,toss,he,hi]
    ring
  · simp [conditional,he,hide,Layer.deterministic,fixed]

omit [Fintype α] in
theorem bit_transfer (g : Board α) (p : ℝ) (F : Symbol (α ⊕ α)) :
    transfer (chance p) (toss g) F =
      fun x => mix p (F x) (F (readout g x)) := by
  funext x
  simp [transfer,toss,chance,mix,add_comm]

def Trial.bit (g : Board α) (D : Finset α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : Linked 1 (arrow g)) (hs : ∀ B, Disjoint B D → Seen B g (move 1))
    (ht : ∀ F, Stable F → Stable (fun x => mix p (F x) (F (readout g x)))) :
    Trial α Bool where
  wt := chance p
  wire := toss g
  view := hide D
  fresh := conditional g D hp h
  pos r := by cases r; exact sub_nonneg.mpr hp.2; exact hp.1
  total := by simp [chance]
  stable F hf := by rw [bit_transfer]; exact ht _ hf
  seen B r := by
    by_cases he : Disjoint B D
    · cases r
      · simp only [hide,ite_eq_left he]; exact seen_refl _ _
      · simpa [hide,he,toss] using hs B he
    · simp only [hide,ite_eq_right he]; exact seen_refl _ _
  integrate := bit_integral g D hp h

def Trial.swap (i j : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : Trial α Bool :=
  .bit (move (Equiv.swap i j)) {i,j} hp (by rw [arrow_move]; exact swap_linked i j)
    (by
      intro B h k hk
      have h1 : k ≠ i := fun he => disjoint_left.mp h hk (by simp [he])
      have h2 : k ≠ j := fun he => disjoint_left.mp h hk (by simp [he])
      simp [move,clear,Equiv.swap_apply_of_ne_of_ne h1 h2])
    (by
      intro F hF
      simp only [read_move,sumCongr_swap]
      exact hF.shuffle _ _ hp)

def Trial.pin (i : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : Trial α Bool :=
  .bit (stop {i}) {i} hp (by rw [arrow_stop]; exact kill_linked i)
    (by
      intro B h k hk
      have h1 : k ≠ i := fun he => disjoint_left.mp h hk (by simp [he])
      simp [stop,move,clear,h1])
    (by
      intro F hF
      have he := hF.average (.inr i) (z := 1-p)
        ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
      simpa only [Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel, read_stop,mix] using he)

end Dyson.Core.Exposure
