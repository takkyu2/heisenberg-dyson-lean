module
public import Dyson.Core.Stable.Close

/-! The Rayleigh determinant follows at the real boundary, including
the identically zero branch. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function

variable {α : Type} [DecidableEq α] {F : Symbol α} {i j : α}

theorem Multi.expand (h : Multi F) (z : α → ℂ) (hij : i ≠ j) (v w : ℂ) :
    F (two z i j v w) = form (F z) (HalfPlane.coeff F i z) (HalfPlane.coeff F j z)
      (HalfPlane.coeff (HalfPlane.coeff F i) j z) (v-z i) (w-z j) := by
  obtain ⟨a,b,c,d,hf⟩ := h.pair z hij
  have he (x : ℂ) : F (update z i x) = form a b c d x (z j) := by
    rw [← hf,two,update_comm hij x (z j) z,update_eq_self]
  have hg (x : ℂ) : F (update z j x) = form a b c d (z i) x := by
    rw [← hf,two,update_eq_self]
  have hk : F z = form a b c d (z i) (z j) := by simpa using he (z i)
  simp only [HalfPlane.coeff,update_comm hij.symm (f := z),hk,he,hg]
  simp only [two] at hf ⊢
  simp only [hf,form]
  ring

variable [Fintype α]

def freeze (F : Symbol α) (s : Finset α) (r : α → ℝ) : Symbol α :=
  fun z => F (fun i => if i ∈ s then (r i:ℂ) else z i)

theorem Stable.freeze (h : Stable F) (s : Finset α) (r : α → ℝ) : Stable (freeze F s r) := by
  induction s using Finset.induction_on with
  | empty => simpa [HalfPlane.freeze]
  | @insert i s hi ih =>
    convert ih.real i (r i) using 1
    funext z
    unfold HalfPlane.freeze
    congr 1
    funext k; by_cases hk : k = i <;> simp [hk,hi]

theorem rayleigh (h : Stable F) (hij : i ≠ j)
    {a b c d : ℝ} (ha : F 1 = a) (hb : coeff F i 1 = b)
    (hc : coeff F j 1 = c) (hd : coeff (coeff F i) j 1 = d) :
    a*d ≤ b*c := by
  let s : Finset α := Finset.univ \ {i,j}
  let H := freeze F s 1
  have he (v w : ℂ) :
      H (two (fun _ => I) i j (v+1) (w+1)) = form a b c d v w := by
    have ht : H (two (fun _ => I) i j (v+1) (w+1)) = F (two 1 i j (v+1) (w+1)) := by
      unfold H freeze
      congr 1
      funext k
      by_cases hi : k = i
      · subst k; simp [two,s,hij]
      by_cases hj : k = j
      · subst k; simp [two,s]
      simp [two,s,hi,hj]
    rw [ht,h.multi.expand _ hij,ha,hb,hc,hd]
    simp
  rcases (h.freeze s 1).alt with h0|hf
  · have hz (v w : ℂ) : form a b c d v w = 0 := by rw [← he]; exact congrFun h0 _
    have ha0 : a = 0 := by simpa [form] using hz 0 0
    have hb0 : b = 0 := by simpa [form,ha0] using hz 1 0
    simp [ha0,hb0]
  · apply real_rayleigh
    intro v w hv hw
    rw [← he]
    have hu : Upper (fun _ : α => I) := fun _ => by simp
    exact hf _ ((hu.set i (t := v+1) (by simpa)).set j (by simpa))

end Dyson.Core.HalfPlane
