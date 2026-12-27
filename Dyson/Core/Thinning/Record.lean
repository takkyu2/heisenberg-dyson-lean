module
public import Dyson.Core.Thinning.Kernel

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}
open Boxes
variable {R : ℕ} {p : Site L → ι} {v : Labels L R} {x y : Site L}
variable {d : ι → ℝ} {K : Reg (Site L)} {π τ : Perm (Site L)}

def reservoir (p : Site L → ι) (k : ℕ) (b a : ℝ) :=
  stamp (tag p k b) (remainder (touch p) action a)

def record (p : Site L → ι) (k : ℕ) (b a s : ℝ) (J : Finset ι) :=
  Window.batch (reservoir p k b a) univ J * free L (s-a)

theorem record_good (hr : 0 < R) (hl : R ≤ L) (ha : 0 < a) (hs : a ≤ s)
    (k : ℕ) (J : Finset (Labels L R)) :
    Good (record (label hr hl) k (markRate R a) a s J) :=
  ((regular_extract hr hl ha k).batch
    (fun _ => (tag_ok _ _).scale (floorRate_pos ha _).le) _ _).mul
      (free_pos _ (sub_nonneg.mpr hs))

theorem reservoir_eq (p : Site L → ι) (k : ℕ) (b a : ℝ) (J : Finset ι) :
    reservoir p k b a J = block J (tag p k b) * safeK p a J := by
  rw [reservoir,stamp,remainder_empty]; rfl

theorem record_total (p : Site L → ι) (k : ℕ) (b a s : ℝ) :
    ∑ J ∈ univ.powerset, record p k b a s J = free L s := by
  simp only [record,← Finset.sum_mul,batch_total,reservoir_eq,block_empty,one_mul,safeK,safe_empty]
  exact free_semigroup _ _ _

theorem record_first (p : Site L → ι) (k : ℕ) (b a s : ℝ) (i : ι) :
    (∑ J ∈ univ.powerset, if i ∈ J then record p k b a s J else 0) =
    b • (tagger (cell p i) k * (safeK p a {i} * free L (s-a))) := by
  have he := congrArg (fun A => A * free L (s-a))
    (batch_first (reservoir p k b a) (mem_univ i))
  simp only [Finset.sum_mul,ite_mul,zero_mul,reservoir_eq] at he
  simpa [record,block,tag,Matrix.smul_mul,mul_assoc] using he

theorem block_scale (Y : ι → Reg α) (b : ℝ) (I : Finset ι) :
    block I (fun i => b • Y i) = (∏ _i ∈ I, b) • block I Y := by
  rw [← prod_map_toList,block,block]
  generalize I.toList = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm b]

theorem reservoir_induces (p : Site L → ι) (k : ℕ) (ha : b ≠ 0) (a : ℝ) (d : ι → ℝ)
    (J : Finset ι) :
    Induces (scaleSet (fun i => d i / b) (reservoir p k b a) J)
      (scaleSet d (packed (boxes p k) (emptySpin p a)) J) := by
  rw [scaleSet,reservoir_eq]
  unfold tag
  rw [block_scale,Matrix.smul_mul,smul_smul,← prod_mul_distrib]
  simp only [div_mul_cancel₀ _ ha]
  exact ((Induces.block (fun i => tag_induces (cell p i) k) J).mul (safeK_spin p a J)).scale _

theorem record_prod (p : Site L → ι) (k : ℕ) (hb : b ≠ 0) (a s : ℝ) (d : ι → ℝ) :
    Induces (∑ J ∈ univ.powerset, (∏ i ∈ J, (1-d i/b)) • record p k b a s J)
      (insertion p k a s d) := by
  simp only [record,← Matrix.smul_mul,← Finset.sum_mul]
  rw [batch_prod]
  exact (Induces.diff (reservoir_induces p k hb a d) univ).mul (free_spin L (s-a))

end Dyson.Core.Thinning
