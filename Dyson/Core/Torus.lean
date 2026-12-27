module
public import Dyson.Core.Winding
public import Dyson.Core.Gibbs

/-! Positive coordinate edges on the three-dimensional torus.  For
L ≥ 3 they enumerate the nearest-neighbour bonds without repetition. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Edge (L : ℕ) := Site L × Fin 3

variable {L : ℕ}

def unitStep (L : ℕ) (k : Fin 3) : Site L := Pi.single k 1
def tip (e : Edge L) := e.1 + unitStep L e.2
def adjacent (i j : Site L) : Prop :=
  ∃ k : Fin 3, j = i + unitStep L k ∨ i = j + unitStep L k

theorem edge_iff (i j : Site L) : adjacent i j ↔
    ∃ e : Edge L, (i = e.1 ∧ j = tip e) ∨ (j = e.1 ∧ i = tip e) := by
  constructor
  · rintro ⟨k,h|h⟩
    · exact ⟨(i,k), Or.inl ⟨rfl,h⟩⟩
    · exact ⟨(j,k), Or.inr ⟨rfl,h⟩⟩
  · rintro ⟨⟨x,k⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨k,Or.inl rfl⟩
    · exact ⟨k,Or.inr rfl⟩

private theorem one_ne (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  simpa using mt (ZMod.natCast_eq_zero_iff 1 L).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

theorem endpoints (hL : 3 ≤ L) (e : Edge L) : e.1 ≠ tip e := by
  intro h
  have hs := congrFun (left_eq_add.mp h) e.2
  exact one_ne hL (by simpa [unitStep] using hs)

theorem edge_unique (hL : 3 ≤ L) {e f : Edge L}
    (h : (e.1 = f.1 ∧ tip e = tip f) ∨ (e.1 = tip f ∧ tip e = f.1)) : e = f := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply Prod.ext h₁
    unfold tip at h₂
    rw [h₁] at h₂
    have hd := congrFun (add_left_cancel h₂) e.2
    by_contra hn
    exact one_ne hL (by simpa [unitStep, Pi.single_apply, hn] using hd)
  · unfold tip at h₁ h₂
    rw [← h₂, add_assoc] at h₁
    have hd := congrFun (left_eq_add.mp h₁) e.2
    by_cases he : e.2 = f.2
    · have hz : ((2:ℕ) : ZMod L) = 0 := by
        simpa [unitStep, he, one_add_one_eq_two] using hd
      exact False.elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        ((ZMod.natCast_eq_zero_iff 2 L).mp hz))
    · exact False.elim (one_ne hL (by simpa [unitStep, Pi.single_apply, he] using hd))

def axis (e : Edge L) : ℤ := if e.2 = 0 then 1 else 0

def bond (e : Edge L) : Lift (Site L) where
  perm := Equiv.swap e.1 (tip e)
  disp i := (if i = e.1 then axis e else 0) - (if i = tip e then axis e else 0)

theorem tip_coord (e : Edge L) : tip e 0 = e.1 0 + (axis e : ZMod L) := by
  by_cases h : e.2 = 0 <;> simp [tip, unitStep, axis, h, Ne.symm]

theorem bond_compatible (hL : 3 ≤ L) (e : Edge L) : Compatible (fun i => i 0) (bond e) := by
  intro i
  have he := endpoints hL e
  by_cases hl : i = e.1
  · subst i; simp [bond, he, tip_coord]
  by_cases hr : i = tip e
  · subst i; simp [bond, he.symm, tip_coord]
  simp [bond, Equiv.swap_apply_of_ne_of_ne hl hr, hl, hr]

def path (n : ℕ) (w : Fin n → Edge L) := word bond n w

theorem path_compatible (hL : 3 ≤ L) (n : ℕ) (w : Fin n → Edge L) :
    Compatible (fun i => i 0) (path n w) :=
  compatible_word _ _ (bond_compatible hL) n w

variable [NeZero L]

theorem volume (L : ℕ) [NeZero L] : Fintype.card (Site L) = L^3 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem edge_count (L : ℕ) [NeZero L] : Fintype.card (Edge L) = 3*L^3 := by
  rw [Fintype.card_prod, volume, Fintype.card_fin, mul_comm]

theorem bond_total (e : Edge L) : ∑ i, (bond e).disp i = 0 := by
  simp [bond, Finset.sum_sub_distrib]

theorem bond_current (e : Edge L) (σ : Spin (Site L)) :
    current (bond e) σ = (charge (σ e.1) - charge (σ (tip e))) * axis e := by
  simp [current, bond, mul_sub, Finset.sum_sub_distrib, mul_ite, sub_mul]

theorem path_total (hL : 3 ≤ L) (n : ℕ) (w : Fin n → Edge L) :
    ∑ c, winding L (path n w) c = 0 :=
  winding_sum (path_compatible hL n w) (total_word bond bond_total n w)

def twist (L : ℕ) (θ : ℂ) := Complex.I * θ / L

theorem exponent (hL : 3 ≤ L) (n : ℕ) (w : Fin n → Edge L) (h θ : ℂ)
    (c : Cycle (path n w)) :
    loopExponent h (twist L θ) (path n w) c =
      h * length (path n w) c / 2 + Complex.I * θ * winding L (path n w) c := by
  unfold loopExponent twist
  rw [← mul_winding (path_compatible hL n w)]
  push_cast
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

def torusZ (L : ℕ) [NeZero L] (β t : ℝ) (h θ : ℂ) :=
  partition (bond (L := L)) β t (field _ h) (twist L θ)

theorem torus_cycles (hL : 3 ≤ L) (β t : ℝ) (h θ : ℂ) :
    HasSum (fun n : ℕ => (wordWeight (Edge L) (β*t) n : ℂ) *
      ∑ w : Fin n → Edge L, ∏ c : Cycle (path n w),
        let u := h * length (path n w) c / 2 + Complex.I * θ * winding L (path n w) c
        Complex.exp u + Complex.exp (-u))
      ((vacuum (Edge L) (β*t) : ℂ) * torusZ L β t h θ) := by
  convert gibbs_cycles (bond (L := L)) β t h (twist L θ) using 1 <;> try rfl
  funext n
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  change _ = cycleTrace h (twist L θ) (path n w)
  simp only [cycleTrace, exponent hL]

end Dyson.Core
