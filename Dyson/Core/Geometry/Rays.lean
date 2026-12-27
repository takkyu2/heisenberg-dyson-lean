module
public import Dyson.Core.Geometry.Scales

/-! Six disjoint coordinate rays and growth of a long open path. -/

@[expose] public section
namespace Dyson.Core.Geometry
open Finset Function
attribute [local irreducible] ball

abbrev Arm := Fin 3 × Bool

def ray (c : Point) (a : Arm) (n : ℕ) : Point :=
  update c a.1 (if a.2 then c a.1 + n else c a.1 - n)

variable {L n : ℕ} {A : Region} {c : Point} {a : Arm}

theorem ray_move (c : Point) (a : Arm) (n : ℕ) : step (ray c a n) (ray c a (n+1)) := by
  refine ⟨a.1,fun i hi => by simp [ray,hi],?_⟩
  simp only [ray,update_self]; split <;> omega

theorem ray_zero (c : Point) (a : Arm) : ray c a 0 = c := by simp [ray]

theorem ray_near (c : Point) (a : Arm) (n : ℕ) : near c (ray c a n) n := by
  intro i
  by_cases he : i = a.1
  · subst i; simp only [ray,update_self]; split <;> omega
  · simp [ray,he]

theorem ray_walk (h : ∀ j ≤ n, A (ray c a j)) : Walk A c (ray c a n) := by
  induction n with
  | zero => simpa only [ray_zero] using (Path.start (R := step) (h 0 le_rfl))
  | succ n ih => exact (ih (fun j hj => h j (by omega))).more (ray_move _ _ _) (h _ le_rfl)

theorem ray_distinct {b : Arm} {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : ray c a i = ray c b j) : a = b := by
  have hk := congrFun he a.1
  by_cases h : a.1 = b.1
  · apply Prod.ext h
    simp only [ray,h,update_self] at hk
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all <;> omega
  · simp only [ray,update_self,update_of_ne h] at hk
    split at hk <;> omega

theorem short_witness {B : Finset (Site L)} (hl : 82 < L)
    (hc : holes B c) (hn : ¬reaches (holes B) 20 c) :
    ∃ T ∈ (ball (proj L c) 41).powersetCard 6, T ⊆ B := by
  have h (a : Arm) : ∃ j, 0 < j ∧ j ≤ 41 ∧ proj L (ray c a j) ∈ B := by
    by_contra! he
    apply hn
    refine ⟨ray c a 41,ray_walk ?_,?_⟩
    · intro j hj
      rcases j.eq_zero_or_pos with rfl|hp
      · rw [ray_zero]; exact hc
      · exact he _ hp hj
    · intro hm
      have ht := hm a.1
      simp only [ray,update_self] at ht
      split at ht <;> omega
  choose j hj hk hh using h
  let v := fun a => proj L (ray c a (j a))
  have ht (a : Arm) : near c (ray c a (j a)) 41 := (ray_near _ _ _).mono (hk a)
  have hi : Function.Injective v := fun a b hab =>
    ray_distinct (hj _) (hj _) (lift_square (ht a) (ht b) (by omega : 41+41 < L) hab)
  refine ⟨univ.image v,mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun i _ =>
    mem_ball.mpr (project_near L (ht i))),?_⟩,image_subset_iff.mpr (fun i _ => hh i)⟩
  rw [card_image_of_injective _ hi,card_univ]; decide

theorem grow {d e r : ℕ} (hd : 0 < d) (he : e ≤ 2*d) (hr : 5*d ≤ r)
    (hw : NoWall c r A d) (h : reaches A d c) : reaches A e c := by
  have hm := h.long_inside (near_self c 0) (show 0+(d+d)+1 ≤ r by omega)
  obtain ⟨z,hz,hh⟩ := join_set (by omega : d < r) hw (A := side c r A)
    (fun _ h => h.1) (fun _ h g => ⟨h,g⟩) ⟨near_self _ _,h.opened⟩ hm (face_connected c r r)
    (fun _ h => h.1) (long_face c (by omega) (by omega))
  refine ⟨z,hh.mono (fun _ h => h.2),?_⟩
  intro he'
  have := he' 0; have := hz.2; omega

theorem Clean.grow {r : ℕ} (h : Clean A c r n) (hr : 20 ≤ r) (hc : reaches A 20 c) :
    reaches A (width n) c := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have := width_le hr n
    exact Geometry.grow (width_pos n) (width_succ n).2 (by omega : 5*width n ≤ 20*radius r n)
      (h n (by omega)) (ih (h.drop (by omega)))

end Dyson.Core.Geometry
