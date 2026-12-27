module
public import Dyson.Core.OrbitLaw.Holes

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Network Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}

theorem range (hh : 0 ≤ h) : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩

def showRate (h : ℝ) (j : ℕ) := 2*exp (-h)^j/(1+exp (-h)^j)

theorem show_rate (hh : 0 ≤ h) (j : ℕ) : showRate h j ∈ Set.Icc (0:ℝ) 1 := by
  have he := pow_le_one₀ (range hh).1 (range hh).2 (n:=j)
  unfold showRate
  exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem phase_prod (a : Lift α) (h : ℝ) :
    phase h a.perm = ∏ c, (1+exp (-h)^length a c) := by
  rw [← show ∏ c, (exp (-h)^length a c+1) = ∏ c, (1+exp (-h)^length a c) by
      simp_rw [add_comm (1:ℝ)],Finset.prod_add,phase,PortsMix.Z]
  change (∑ B, if Closed a B then PortsMix.pay _ B else 0) = _
  rw [← sum_filter,show univ.filter (Closed a) = domain a from rfl,sum_closed]
  simp [PortsMix.pay,sites_size,Finset.prod_pow_eq_pow_sum]

theorem card_inside (a : Lift α) (S : Finset (Cycle a)) :
    (inside a (sites a S)).card = 2^S.card := by
  simpa using inside_sum a S (fun _ => (1:ℕ))

def weight (h : ℝ) (π : Equiv.Perm α) (B : Finset α) :=
  Pin.part (exp (-h)) (Exposure.move π) B / phase h π

def draw (h : ℝ) (π : Equiv.Perm α) : (Finset α → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ B, weight h π B * f B
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm,
    RingHom.id_apply,Finset.mul_sum]

theorem draw_eq (h : ℝ) (π : Equiv.Perm α) (f : Finset α → ℝ) :
    draw h π f = ∑ B, weight h π B * f B := rfl

theorem ticket_eq (a : Lift α) (h : ℝ) (S : Finset (Cycle a)) :
    weight h a.perm (sites a S) = ticket (fun c => showRate h (length a c)) univ S := by
  have he (c : Cycle a) : 1-showRate h (length a c) =
      (1-exp (-h)^length a c)/(1+exp (-h)^length a c) := by
    unfold showRate;field_simp;ring
  unfold weight
  rw [part_vacancy a,ite_eq_left (sites_closed a S),card_inside,vacancy_eq,phase_prod,
    ← prod_sdiff (subset_univ S),ticket]
  simp only [he]
  simp only [seed,zero_mul,Real.exp_zero,mul_one,showRate,prod_div_distrib,prod_mul_distrib,
    prod_const,Nat.cast_pow,Nat.cast_ofNat,sites_size,Finset.prod_pow_eq_pow_sum]
  ring

theorem roulette (a : Lift α) (h : ℝ) (f : Finset α → ℝ) :
    draw h a.perm f =
      flip (fun c => showRate h (length a c)) univ (fun S => f (sites a S)) := by
  rw [draw_eq,show ∑ B, weight h a.perm B * f B =
      ∑ B ∈ domain a, weight h a.perm B * f B by
        rw [domain,sum_filter]
        exact sum_congr rfl fun B _ => by
          by_cases hb : Closed a B <;> simp [weight,part_vacancy,hb]]
  rw [sum_closed,Revelation.flip]
  simp only [ticket_eq]
  congr 1

theorem draw_mono (hh : 0 ≤ h) (π : Equiv.Perm α) {f g : Finset α → ℝ}
    (hf : ∀ B, Closed (plain π) B → f B ≤ g B) : draw h π f ≤ draw h π g := by
  apply sum_le_sum
  intro B _
  by_cases hb : Closed (plain π) B
  · exact mul_le_mul_of_nonneg_left (hf B hb) (div_nonneg (Pin.part_pos (range hh) _ _)
      (phase_pos _ _).le)
  have he : weight h π B = 0 := by
    unfold weight
    rw [show π = (plain π).perm from rfl,part_vacancy,ite_eq_right hb,zero_div]
  rw [he,zero_mul,zero_mul]

theorem draw_const (h : ℝ) (π : Equiv.Perm α) (c : ℝ) : draw h π (fun _ => c) = c :=
  (roulette (plain π) _ _).trans (flip_const _ _ _)

def mobile (x : α) (B : Finset α) := Ledger.one (x ∉ B)
def seen (x : α) (B : Finset α) := Ledger.one (x ∈ B)
theorem complements (x : α) (B : Finset α) : mobile x B = 1-seen x B := by
  by_cases h : x ∈ B <;> simp [mobile,seen,Ledger.one,h]

theorem probability (a : Lift α) (x : α) (h : ℝ) :
    draw h a.perm (seen x) = showRate h (length a (orbit a x)) := by
  rw [roulette]
  let c := orbit a x
  let p := fun i => showRate h (length a i)
  rw [← insert_erase (mem_univ c),flip_split _ _ (notMem_erase _ _)]
  refine Eq.trans ?_ (flip_const p (univ.erase c) (p c))
  refine sum_congr rfl fun S hS => ?_
  have hn : orbit a x ∉ S := fun hc => (mem_erase.mp (mem_powerset.mp hS hc)).1 rfl
  simp [seen,Ledger.one,hn,p,c]

theorem complement_prob (a : Lift α) (x : α) (h : ℝ) :
    draw h a.perm (mobile x) = 1-showRate h (length a (orbit a x)) := by
  rw [show mobile x = (fun _ => 1) - seen x from funext (complements x),
    map_sub,draw_const,probability]

end Dyson.Core.Labels
