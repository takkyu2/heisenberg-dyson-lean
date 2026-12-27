module
public import Dyson.Core.Located.Product

@[expose] public section
noncomputable section
namespace Dyson.Core.Located
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw Labels Dyson.Core.Geometry Process
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {a : Lift α} {B : Finset α} {l : Filter I} {w : ι → Point}

def visit (r : ℕ) (f : α → α) (x : α) :=
  univ.image fun i : Fin r => f^[i.val] x

def cut (h : ℝ) (r : ℕ) (f : α → α) (S : Finset α) :=
  if ∃ x ∈ S, Far r f x then (0:ℝ) else
    ∏ C ∈ S.image (visit r f), showRate h C.card

theorem cut_unit (hh : 0 ≤ h) (r : ℕ) (f : α → α) (S : Finset α) :
    cut h r f S ∈ Set.Icc (0:ℝ) 1 := by
  rw [cut];split
  · norm_num
  exact ⟨prod_nonneg (fun c _ => (show_rate hh _).1),
    (Finset.prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun c _ => (show_rate hh _).1)
      (fun c _ => (show_rate hh _).2)).trans_eq (by simp)⟩

theorem short_visit [Fintype α] (a : Lift α) (x : α) (hf : ¬Far r a.perm x) :
    visit r a.perm x = sites a {orbit a x} := by
  unfold Far at hf
  push Not at hf
  obtain ⟨i,hi,he⟩ := hf
  ext y
  rw [mem_sites,mem_singleton,visit,mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (onOrbit a x j.val).property
  intro hy
  obtain ⟨n,hn⟩ := (orbit_eq.mp hy.symm).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  exact ⟨⟨n%i.val,(Nat.mod_lt _ hi).trans i.isLt⟩,mem_univ _,
    ((show IsPeriodicPt a.perm i.val x from he).iterate_mod_apply n).trans hn⟩

theorem cutoff [Fintype α] (hh : 0 ≤ h) (r : ℕ) (a : Lift α) (S : Finset α) :
    |draw h a.perm (allSeen S) - cut h r a.perm S| ≤ 2*exp (-h)^r := by
  rw [cut]
  split
  next hx =>
    obtain ⟨x,hx,hf⟩ := hx
    have hp : 0 ≤ draw h a.perm (allSeen S) :=
      (draw_const h _ 0).symm.le.trans (draw_mono hh _ fun _ _ => Ledger.one_nn _)
    rw [sub_zero,abs_of_nonneg hp]
    exact required_le a hh _ hx hf
  next hx =>
    let g := fun c => sites a {c}
    have hg : Injective g := fun i j he => singleton_injective
      ((collect_cycles a {i}).symm.trans ((congrArg (fun T : Finset α => T.image (orbit a)) he).trans
        (collect_cycles a {j})))
    have he : S.image (visit r a.perm) = (S.image (orbit a)).image g := by
      rw [image_image]
      exact image_congr fun x hx' => short_visit _ _ (fun hf => hx ⟨x,hx',hf⟩)
    rw [required,he,prod_image hg.injOn]
    simp only [g,sites_size,sum_singleton,sub_self,abs_zero]
    positivity

end Dyson.Core.Located
