module
public import Dyson.Core.Packing.Dot
public import Dyson.Core.Packing.Embed

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable (e : κ × ι ↪ α)

theorem pack_pair (k : κ) (i j : ι) :
    pack e (place k (pair i j)) = pair (e (k,i)) (e (k,j)) := by
  by_cases h : i=j
  · subst j
    have he {β : Type} [Fintype β] [DecidableEq β] (x : β) : pair x x = 1 := by
      ext σ τ; simp [pair,swapSpin,Matrix.one_apply]
    rw [he,he,map_one,map_one]
  rw [pair_dot h,pair_dot (show e (k,i) ≠ e (k,j) by simp [h])]
  simp only [map_add,map_smul,map_one,map_mul,pack_place]

theorem place_h (k : κ) {A : Mat ι} (ha : A.IsHermitian) :
    (place k A).IsHermitian := by
  ext x y
  rw [conjTranspose_apply,place_apply,place_apply,star_mul,ha.apply,mul_comm]
  congr 1
  rw [star_prod]
  exact prod_congr rfl fun j _ => by simp [eq_comm]

theorem copies_h (κ : Type) [DecidableEq κ] [Fintype κ] {A : Mat ι} (ha : A.IsHermitian) :
    (copies κ A).IsHermitian := hermitian_sum _ (fun k => place_h k ha)

def independent (A : Op ι) := pack e (copies κ A)

theorem independent_h {A : Op ι} (ha : A.IsHermitian) : (independent e A).IsHermitian :=
  pack_h _ (copies_h _ ha)

theorem log_change {A D : Op ι} (ha : A.IsHermitian) (hd : D.IsHermitian) :
    logZ (independent e (A+D)) - logZ (independent e A) =
      Fintype.card κ * (logZ (A+D)-logZ A) := by
  rw [independent,independent,log_shift _ (copies_h _ (ha.add hd)) (copies_h _ ha),
    copies_logZ (ha.add hd),copies_logZ ha,mul_sub]

theorem budget {H : Op α} {A D : Op ι} {c : ℝ} (hh : H.IsHermitian) (ha : A.IsHermitian)
    (hd : D.IsHermitian) (hc : ∀ G : Op α, State G → |avg G (H - independent e A)| ≤ c) :
    avg (exp H) (independent e D) ≤ Fintype.card κ * (logZ (A+D)-logZ A) + 2*c := by
  have hi := independent_h e ha
  have hf := tangent hi hh
  have hg := tangent hh (independent_h e (ha.add hd))
  have he : independent e (A+D)-H = independent e D - (H-independent e A) := by
    simp only [independent,copies,map_add,sum_add_distrib]; abel
  rw [he,map_sub] at hg
  have h₁ := (abs_le.mp (hc _ (thermal hi))).1
  have h₂ := (abs_le.mp (hc _ (thermal hh))).2
  linarith [log_change e ha hd]

end Dyson.Core.Packing
