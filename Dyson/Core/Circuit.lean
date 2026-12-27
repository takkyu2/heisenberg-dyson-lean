module
public import Dyson.Core.Gates

/-! The constant determinant coefficient is exactly the indicator of
no interior circuit. Missing arrows (killing) are permitted. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {α β : Type}

def Routing (X : M α) : Prop :=
  ∀ i, (∀ j, X i j = 0) ∨ ∃ j, X i j = 1 ∧ ∀ k, k ≠ j → X i k = 0

def Trapped (X : M α) (S : Set α) := ∀ i ∈ S, ∃ j ∈ S, X i j ≠ 0
def Acyclic (X : M α) := ∀ S : Set α, S.Nonempty → ¬Trapped X S
def captive (X : M α) (i : α) := ∃ S : Set α, i ∈ S ∧ Trapped X S

theorem route_routing [DecidableEq α] (π : Equiv.Perm α) : Routing (route π) := by
  intro i
  exact Or.inr ⟨π i,by simp [route],fun k hk => by simp [route, Ne.symm hk]⟩

theorem Routing.sub {X : M α} (h : Routing X) (f g : β → α) (hg : Function.Injective g) :
    Routing (X.submatrix f g) := by
  intro i
  rcases h (f i) with he | ⟨j,hj,ho⟩
  · exact Or.inl (fun k => he (g k))
  by_cases hy : ∃ k, g k = j
  · obtain ⟨k,rfl⟩ := hy
    exact Or.inr ⟨k,hj,fun l hl => ho _ (fun he => hl (hg he))⟩
  · exact Or.inl (fun k => ho _ (fun he => hy ⟨k,he⟩))

theorem captive_step {X : M α} (i : α) :
    captive X i ↔ ∃ j, X i j ≠ 0 ∧ captive X j := by
  constructor
  · rintro ⟨S,hi,hS⟩
    obtain ⟨j,hj,hij⟩ := hS i hi
    exact ⟨j,hij,S,hj,hS⟩
  · rintro ⟨j,hij,S,hj,hS⟩
    refine ⟨insert i S,Set.mem_insert i S,?_⟩
    rintro k (rfl|hk)
    · exact ⟨j,Set.mem_insert_of_mem _ hj,hij⟩
    · obtain ⟨l,hl,hkl⟩ := hS k hk
      exact ⟨l,Set.mem_insert_of_mem _ hl,hkl⟩

theorem trapped_extends {X : M α} {Y : M β} (f : α → β)
    (h : ∀ i j, Y (f i) (f j) = X i j) (hc : ¬Acyclic X) : ¬Acyclic Y := by
  intro hy
  apply hc
  intro S hs he
  apply hy (f '' S) (hs.image f)
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨j,hj,hij⟩ := he i hi
  exact ⟨f j,Set.mem_image_of_mem f hj,by rwa [h]⟩

variable [Fintype α] [DecidableEq α]

theorem Routing.mul_captive {X : M α} (h : Routing X) :
    X.mulVec (({i | captive X i} : Set α).indicator (fun _ => 1)) =
      ({i | captive X i} : Set α).indicator (fun _ => 1) := by
  classical
  funext i
  rw [Matrix.mulVec, dotProduct]
  rcases h i with he | ⟨j,hj,ho⟩
  · have hc : ¬captive X i := by rw [captive_step]; simp [he]
    simp [he, hc]
  · rw [Fintype.sum_eq_single j (fun k hk => by rw [ho k hk, zero_mul]), hj, one_mul]
    have hc : captive X i ↔ captive X j := by
      rw [captive_step i]
      constructor
      · rintro ⟨k,hk,hc⟩
        have heq : k = j := by by_contra hne; exact hk (ho k hne)
        rwa [← heq]
      · exact fun he => ⟨j,by simp [hj],he⟩
    simp [Set.indicator, hc]

theorem Routing.det_zero {X : M α} (h : Routing X) (hc : ¬ Acyclic X) :
    (1-X).det = 0 := by
  classical
  by_contra hd
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (1-X)).mpr (isUnit_iff_ne_zero.mpr hd))
  have he : ({i | captive X i} : Set α).indicator (fun _ => (1:ℝ)) = 0 := by
    apply hi
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h.mul_captive, sub_self, Matrix.mulVec_zero]
  apply hc
  rintro S ⟨i,hi'⟩ hs
  have ht : captive X i := ⟨S,hi',hs⟩
  simpa [ht] using congrFun he i

omit [Fintype α] [DecidableEq α] in
theorem Acyclic.diag {X : M α} (h : Acyclic X) (i : α) : X i i = 0 := by
  by_contra he
  apply h {i} (Set.singleton_nonempty _)
  rintro j rfl'
  have : j = i := rfl'
  subst j
  exact ⟨i,rfl,he⟩

theorem Acyclic.det_one {X : M α} (h : Acyclic X) : (1-X).det = 1 := by
  rw [Matrix.det_apply', Fintype.sum_eq_single 1]
  · simp [h.diag]
  · intro π hp
    have hs : {i | π i ≠ i}.Nonempty := by
      by_contra he
      exact hp (Equiv.ext fun i => by_contra fun hh => he ⟨i,hh⟩)
    suffices he : ∏ i, (1-X) (π i) i = 0 by rw [he,mul_zero]
    by_contra hn
    have hn' := Finset.prod_ne_zero_iff.mp hn
    apply h _ hs
    intro i hi
    obtain ⟨j,rfl⟩ := π.surjective i
    change π (π j) ≠ π j at hi
    have hj : π j ≠ j := fun he => hi (congrArg π he)
    refine ⟨j,hj,?_⟩
    intro hz
    exact hn' j (Finset.mem_univ _) (by simp [hj,hz])

theorem det_indicator {X : M α} (h : Routing X) [Decidable (Acyclic X)] :
    (1-X).det = if Acyclic X then 1 else 0 := by
  split
  next he => exact he.det_one
  next he => exact h.det_zero he

end Dyson.Core.Network
