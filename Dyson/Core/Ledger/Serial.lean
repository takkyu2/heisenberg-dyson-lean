module
public import Dyson.Core.Ledger.Price
public import Dyson.Core.Arch.Tape

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}

theorem swap_right (σ : Equiv.Perm α) (u v : α) :
    Equiv.swap u v * σ = σ * Equiv.swap (σ.symm u) (σ.symm v) := by
  ext x : 1
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def,Equiv.eq_symm_apply]
  split_ifs <;> simp

theorem phase_swap (hh : 0 ≤ h) (σ : Equiv.Perm α) (u v : α) :
    phase h (σ * Equiv.swap u v) ≤ 4*phase h σ := by
  have ha : PortsMix.Local {u,v} (Equiv.swap u v) := by
    intro x hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
  have ht := PortsMix.batch_upper (μ:=fun π => if π = σ then 1 else 0)
    (fun _ => by split <;> norm_num)
    (ρ:=fun _ => Real.exp (-h)) (fun _ => ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩) ha
  simp only [PortsMix.batch,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show ({u,v} : Finset α).card ≤ 2 from (card_insert_le _ _).trans (by simp))).trans
        (by norm_num)) (phase_pos _ h).le)

def act (a b : ι → α) (x : Bits ι) : List ι → Equiv.Perm α
  | [] => 1
  | i::l => act a b x l * (if x i then Equiv.swap (a i) (b i) else 1)

variable {l u : List ι} {a b : ι → α}

theorem act_empty (a b : ι → α) (x : Bits ι) (hi : i ∉ l) :
    act a b (toggle i x) l = act a b x l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [act,act,ih hi.2,toggle_other (Ne.symm hi.1)]

theorem act_tap (a b : ι → α) (x : Bits ι) (hn : l.Nodup) (hi : i ∈ l) :
    ∃ v w, act a b (toggle i x) l = act a b x l * Equiv.swap v w := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [act,act]
    by_cases hj : i=j
    · subst j
      refine ⟨a i,b i,?_⟩
      rw [act_empty _ _ _ hn.1,toggle_self]
      cases x i <;> simp [mul_assoc]
    obtain ⟨v,w,h⟩ := ih hn.2 ((List.mem_cons.mp hi).resolve_left hj)
    rw [h,toggle_other (Ne.symm hj),mul_assoc,swap_right,← mul_assoc]
    exact ⟨_,_,rfl⟩

theorem safe (a b : ι → α) (hn : l.Nodup) (hh : 0 ≤ h) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Safe (fun x => phase h (act a b x l)) p := by
  refine ⟨hp,fun _ => phase_pos _ _,fun i x => ?_⟩
  by_cases hi : i ∈ l
  · obtain ⟨v,w,he⟩ := act_tap a b x hn hi
    rw [he];exact phase_swap hh _ _ _
  rw [act_empty _ _ _ hi]
  linarith [phase_pos (act a b x l) h]

theorem act_append (a b : ι → α) (x : Bits ι) (l u : List ι) :
    act a b x (l++u) = act a b x u * act a b x l := by
  induction l with
  | nil => simp [act]
  | cons i l ih => simp only [List.cons_append,act,ih,mul_assoc]

theorem act_map {δ : Type} [DecidableEq δ] (a b : ι → α) (x : Bits ι) (f : δ → ι) (l : List δ) :
    act a b x (l.map f) = act (a ∘ f) (b ∘ f) (x ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [act,ih]

end Dyson.Core.Ledger
