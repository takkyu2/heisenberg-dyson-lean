module
public import Dyson.Core.Geometry.Sparsity

/-! A sparse obstruction carried by a binary tree. Leaves are
six-point subsets in radius-24 balls. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset
attribute [local irreducible] ball

def stride (n : ℕ) := 2^(128*n)
def spanAt (n : ℕ) := 20 * stride n

variable {L n : ℕ} {x y : Site L} {p q : Point}
variable {S T B : Finset (Site L)}

def witnesses {L : ℕ} : ℕ → Site L → Finset (Finset (Site L))
  | 0, x => (ball x 24).powersetCard 6
  | n+1, x => (ball x (spanAt (n+1))).biUnion fun y =>
      (witnesses n x ×ˢ witnesses n y).image fun t => t.1 ∪ t.2

theorem stride_ge (n : ℕ) : 1 ≤ stride n := Nat.one_le_iff_ne_zero.mpr (by unfold stride; positivity)

theorem stride_succ (n : ℕ) : 1000 * stride n ≤ stride (n+1) := by
  unfold stride
  rw [Nat.mul_succ,pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (by decide)

theorem stride_mono (n : ℕ) : stride n ≤ stride (n+1) := by have := stride_succ n; omega

theorem span_ge (n : ℕ) : 20 ≤ spanAt n := by unfold spanAt; have := stride_ge n; omega

def Wall (B : Finset (Site L)) := Path (close 4) (fun u => proj L u ∈ B)

theorem mem_ball {r : ℕ} : y ∈ ball x r ↔ Near x y r := Iff.rfl

theorem separate (hx : S ⊆ ball x (2*spanAt n)) (hy : T ⊆ ball y (2*spanAt n))
    (hxy : ¬Near x y (10*stride (n+1))) {a : Site L} {r : ℕ}
    (h1 : (S ∩ ball a r).Nonempty) (h2 : (T ∩ ball a r).Nonempty) :
    stride (n+1) ≤ r := by
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  obtain ⟨hu,h1⟩ := mem_inter.mp hu
  obtain ⟨hv,h2⟩ := mem_inter.mp hv
  have hn := (mem_ball.mp (hx hu)).trans
    ((mem_ball.mp h1).symm.trans ((mem_ball.mp h2).trans (mem_ball.mp (hy hv)).symm))
  by_contra! hr
  have he : 2*spanAt n + (r+(r+2*spanAt n)) ≤ 10*stride (n+1) := by
    unfold spanAt; have := stride_succ n; omega
  exact hxy (Near.mono hn he)

theorem combine_sparse (hx : S ⊆ ball x (2*spanAt n)) (hy : T ⊆ ball y (2*spanAt n))
    (hxy : ¬Near x y (10*stride (n+1))) (hs : S.card = 6*2^n) (ht : T.card = 6*2^n)
    (hs' : Sparse S) (ht' : Sparse T) :
    (S ∪ T).card = 6*2^(n+1) ∧ Sparse (S ∪ T) := by
  constructor
  · have hd : Disjoint S T := by
      intro V h1 h2 v hv
      have he := separate hx hy hxy (r := 0) (a := v)
        ⟨v,mem_inter.mpr ⟨h1 hv,Near.self _ _⟩⟩ ⟨v,mem_inter.mpr ⟨h2 hv,Near.self _ _⟩⟩
      have := stride_ge (n+1); omega
    rw [card_union_of_disjoint hd,hs,ht,pow_succ]; ring
  intro a j
  rw [union_inter_distrib_right]
  by_cases h1 : (S ∩ ball a (2^j)).Nonempty
  · by_cases h2 : (T ∩ ball a (2^j)).Nonempty
    · have hr : (2:ℕ)^(128*(n+1)) ≤ 2^j := separate hx hy hxy h1 h2
      have he := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hr
      have hu : (2:ℕ)^(n+1) ≤ 2^(j/64) := pow_le_pow_right₀ (by decide) (by omega)
      apply (card_union_le _ _).trans
      have h3 := (card_le_card (inter_subset_left (s₁ := S) (s₂ := ball a (2^j)))).trans_eq hs
      have h4 := (card_le_card (inter_subset_left (s₁ := T) (s₂ := ball a (2^j)))).trans_eq ht
      rw [pow_succ] at hu; omega
    · rw [not_nonempty_iff_eq_empty.mp h2,union_empty]; exact hs' a j
  · rw [not_nonempty_iff_eq_empty.mp h1,empty_union]; exact ht' a j

theorem Wall.shell (h : Wall B p q) {r : ℕ} (hr : ¬near p q r) :
    ∃ u, proj L u ∈ B ∧ ¬near p u r ∧ near p u (r+4) ∧ Wall B u q := by
  obtain ⟨a,b,ha,e,hb,hb'⟩ := h.initial (B := box p r) (near_self _ _) hr
  have h0 : Wall B p b := (ha.mono (B := fun u => proj L u ∈ B) fun _ h => h.1).more e hb
  exact ⟨b,hb,hb',ha.last.2.trans e, (h0.reverse (fun _ _ he => near.symm he)).trans h⟩

theorem images_in {d : ℕ} {u : Fin 6 → Point} (h : ∀ i, near p (u i) d) (L : ℕ) :
    univ.image (fun i => proj L (u i)) ⊆ ball (proj L p) d := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact mem_ball.mpr (project_near L (h i))

theorem leaf (h : Wall B p q) (hr : ¬near p q 20) (hl : 48 < L) :
    ∃ S ∈ witnesses 0 (proj L p),
      S ⊆ B ∧ S ⊆ ball (proj L p) 40 ∧ S.card = 6 ∧ Sparse S := by
  have hs (i : Fin 6) := h.shell (r := 4*i.val) (fun he => hr (he.mono (by omega)))
  choose u hu h1 h2 _ using hs
  have ht (i) : near p (u i) 24 := (h2 i).mono (by omega)
  have hi : Function.Injective (fun i => proj L (u i)) := by
    intro i j he
    have he' := lift_square (ht i) (ht j) (by omega : 24+24 < L) he
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (h1 j (he' ▸ (h2 i).mono (show 4*i.val+4 ≤ 4*j.val by omega))).elim
    · exact Fin.ext h
    · exact (h1 i (he'.symm ▸ (h2 j).mono (show 4*j.val+4 ≤ 4*i.val by omega))).elim
  let S := univ.image (fun i => proj L (u i))
  have he : S.card = 6 := by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hk : S ⊆ ball (proj L p) 24 :=
    images_in ht L
  rw [witnesses]
  exact ⟨S,mem_powersetCard.mpr ⟨hk,he⟩,Finset.image_subset_iff.mpr (fun i _ => hu i),
    Finset.Subset.trans hk (ball_mono _ (by decide : 24 ≤ 40)),he,sparse_six he.le⟩

theorem extract (h : Wall B p q) (hr : ¬near p q (spanAt n)) (hl : 3*spanAt n < L) :
    ∃ S ∈ witnesses n (proj L p),
      S ⊆ B ∧ S ⊆ ball (proj L p) (2*spanAt n) ∧ S.card = 6*2^n ∧ Sparse S := by
  induction n generalizing p with
  | zero =>
    have he : spanAt 0 = 20 := by decide
    rw [he] at hl hr ⊢
    simpa only [pow_zero,mul_one] using leaf h hr (by omega)
  | succ n ih =>
    have hh := stride_succ n
    have hn := stride_ge n
    have hsize : 3*spanAt n < L := by unfold spanAt at *; omega
    have hle : spanAt n ≤ spanAt (n+1) := by unfold spanAt; omega
    obtain ⟨S,hs,hsb,hsx,hsc,hsp⟩ := ih h (fun e => hr (e.mono hle)) hsize
    obtain ⟨u,_,hpu,hu,hw⟩ := h.shell (r := 10*stride (n+1))
      (fun e => hr (e.mono (by unfold spanAt; omega)))
    have he : ¬near u q (spanAt n) :=
      fun e => hr ((hu.trans e).mono (by unfold spanAt; omega))
    have hf : ¬Near (proj L p) (proj L u) (10*stride (n+1)) :=
      fun e => hpu (lift_near hu (by unfold spanAt at hl; omega) e)
    obtain ⟨T,ht,htb,hty,htc,htp⟩ := ih hw he hsize
    have ha := (project_near L hu).mono (show 10*stride (n+1)+4 ≤ spanAt (n+1) by
      unfold spanAt; omega)
    refine ⟨S ∪ T,?_,union_subset hsb htb,?_,combine_sparse hsx hty hf hsc htc hsp htp⟩
    · rw [witnesses]
      exact mem_biUnion.mpr ⟨proj L u,mem_ball.mpr ha,
        mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hs,ht⟩,rfl⟩⟩
    · refine union_subset (hsx.trans (ball_mono _ (by omega))) ?_
      intro j hj
      exact mem_ball.mpr ((ha.trans (mem_ball.mp (hty hj))).mono (by unfold spanAt; omega))

end Dyson.Core.Geometry
