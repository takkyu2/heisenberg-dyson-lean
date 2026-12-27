module
public import Dyson.Core.Layer.Gate
public import Dyson.Core.Revelation.Gate

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n : ℕ} [NeZero n]
variable [NeZero L] {s h p : ℝ}

abbrev Mark (n L : ℕ) := Fin n × Edge L

def parity (hL : 2 ∣ L) (e : Edge L) : ZMod 2 := ZMod.castHom hL (ZMod 2) (e.1 e.2)

theorem parity_step (hL : 2 ∣ L) (e : Edge L) :
    parity hL (tip e,e.2) ≠ parity hL e := by
  simp only [parity,tip,Pi.add_apply,unitStep,Pi.single_eq_same,map_add,map_one]
  simp

def slot (hL : 2 ∣ L) (e : Edge L) : Fin 6 :=
  ⟨2*e.2.val + (parity hL e).val,by have := ZMod.val_lt (parity hL e);omega⟩

theorem matching (hL : 2 ∣ L) (e f : Edge L) (he : slot hL e = slot hL f) (hne : e ≠ f) :
    Disjoint (endsAt Prod.fst tip e) (endsAt Prod.fst tip f) := by
  have hh : 2*e.2.val + (parity hL e).val = 2*f.2.val + (parity hL f).val :=
    congrArg Fin.val he
  have := ZMod.val_lt (parity hL e)
  have := ZMod.val_lt (parity hL f)
  have hk : e.2 = f.2 := Fin.ext (by omega)
  have ht : parity hL e = parity hL f := ZMod.val_injective _ (by omega)
  apply disjoint_left.mpr
  intro a ha hb
  simp only [endsAt,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with hb|hb
  · exact hne (Prod.ext hb hk)
  · exact parity_step hL f (by rw [← hk,← hb];exact ht)
  · exact parity_step hL e (by rw [hk,hb];exact ht.symm)
  · unfold tip at hb;rw [hk] at hb
    exact hne (Prod.ext (add_right_cancel hb) hk)

def stamp (hL : 2 ∣ L) (i : Mark n L) : Fin (6*n) :=
  ⟨6*i.1.val + (slot hL i.2).val,by omega⟩

theorem same (hL : 2 ∣ L) {i j : Mark n L} (ht : stamp hL i = stamp hL j) :
    i.1 = j.1 ∧ slot hL i.2 = slot hL j.2 := by
  have he : 6*i.1.val + (slot hL i.2).val = 6*j.1.val + (slot hL j.2).val :=
    congrArg Fin.val ht
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

def cubic (n : ℕ) [NeZero n] (hL : 2 ∣ L) : Gates (Site L) (Mark n L) (6*n) where
  l i := i.2.1
  r i := tip i.2
  t := stamp hL
  sep _ _ h hn := matching hL _ _ (same hL h).2 (fun e => hn (Prod.ext (same hL h).1 e))

def fugacity (n : ℕ) (h : ℝ) := Real.exp (-(h/(6*n)))

theorem field_pow (h : ℝ) : fugacity n h ^ (6*n) = Real.exp (-h) := by
  rw [fugacity,← Real.exp_nat_mul]
  congr 1
  push_cast
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem field_range (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    fugacity n h ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by have := hh.1;have := NeZero.pos n;positivity))⟩

theorem mesh_cost (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    (s/n)*h ≤ 12*s*(1-fugacity n h) := by
  have hc : h/(6*n) ∈ Set.Icc (0:ℝ) 1 := by
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
    exact ⟨by have := hh.1;positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [hh.2])⟩
  have he := mul_le_mul_of_nonneg_left (Revelation.gate_open hc) (show 0 ≤ 12*s by positivity)
  unfold fugacity
  rw [show s/(n:ℝ)*h = 12*s*(h/(6*n)/2) by ring]
  linarith

end Dyson.Core.Layer
