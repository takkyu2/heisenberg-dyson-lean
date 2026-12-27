module
public import Dyson.Core.Layers.Fields

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate

abbrev Slot (ι : Type) (n : Size) := Option (ι × Site n.val)
abbrev Choice (ι : Type) (n : Size) := Slot ι n × Bool

def kick (p : ι → Noise) (n : Size) : Slot ι n → Sys n
  | none => 0
  | some (i,x) => potential (p i) x

theorem kick_tensor (p : ι → Noise) (n : Size) (j : Slot ι n) (a : ℝ) :
    ∃ M : Site n.val → Two, exp (a • kick p n j) = tensor M ∧ ∀ y, Disk.Boost (M y) := by
  rcases j with _|⟨i,x⟩
  · exact ⟨fun _ => 1,by simp [kick,tensor_one],fun _ => Disk.boost_one⟩
  · exact potential_exp _ _ _

theorem kick_fixed (p : ι → Noise) (n : Size) (j : Slot ι n) :
    flipOp _ (kick p n j) = kick p n j := by
  rcases j with _|⟨i,x⟩
  · exact map_zero _
  · exact potential_fixed _ _

def bias (n : Size) (t : ℝ) (w : ℂ) : Sys n := t • w • Z n

def drift (n : Size) (s t : ℝ) (B : ℕ) : Sys n := H n (s-t*loadFactor B)

def scale (ι : Type) [Fintype ι] (n : Size) (t : ℝ) := t*(Fintype.card (Slot ι n):ℝ)
def amp (d h : ℝ) := Real.sqrt (d*h/2)
def signed (d h : ℝ) (b : Bool) := if b then 2*amp d h else -(2*amp d h)

def layer (p : ι → Noise) (n : Size) (B : ℕ) (s t h : ℝ) (w : ℂ) (j : Choice ι n) :=
  exp (h • drift n s t B) * exp (signed (scale ι n t) h j.2 • kick p n j.1) *
    exp (h • bias n t w)

theorem strong_layer (p : ι → Noise) (n : Size) (B : ℕ) (hs : 0 ≤ s-t*loadFactor B)
    (ht : 0 < t) (hh : 0 < h) (hw : 0 < w.re) (j : Choice ι n) :
    Disk.Strong (layer p n B s t h w j) := by
  obtain ⟨M,hM,hb⟩ := kick_tensor p n j.1 (signed (scale ι n t) h j.2)
  let z := (↑(h*t):ℂ)*w
  have he : exp (h • bias n t w) = global (Site n.val) (singleField z) := by
    rw [global_field,field_exp,bias,smul_smul,← Complex.coe_smul,smul_smul]; rfl
  have hd : h • drift n s t B = torusOp n.val (h*(s-t*loadFactor B)) 0 := by
    change h • H n _ = H n _
    rw [H_eq,H_eq,smul_smul]
  rw [layer,hM,he,hd,mul_assoc,global,tensor_mul]
  apply Disk.strong_clock (mul_nonneg hh.le hs)
  intro i
  exact (hb i).strict (Disk.strict_field (by simp [z]; positivity))

theorem flip_layer (p : ι → Noise) (n : Size) (B : ℕ) (s t h : ℝ) (w : ℂ) (j : Choice ι n) :
    flipOp _ (layer p n B s t h w j) = layer p n B s t h (-conj w) j := by
  have he (A : Sys n) : flipOp _ (exp A) = exp (flipOp _ A) := mirror_exp _ _
  have hc (w : ℂ) (A : Sys n) : flipOp _ (w • A) = conj w • flipOp _ A := mirror_c _ _ _
  simp only [layer,drift,bias,map_mul,he,map_smul,mirror_H,kick_fixed,hc,mirror_Z,neg_smul,smul_neg]

end Dyson.Core.Layers
