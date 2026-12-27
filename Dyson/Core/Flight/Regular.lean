module
public import Dyson.Core.Flight.Jacobi

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


variable {A B : Curve α}

def Slope (A : Curve α) : Curve α := fun x =>
  Matrix.of fun i j => deriv (fun y => A y i j) x

def Regular (A : Curve α) (K X Y : M α) := A 0 = K ∧ Slope A 0 = X ∧
  (∀ᶠ x in 𝓝 (0:ℝ), Speed A (Slope A x) x) ∧ Speed (Slope A) Y 0

theorem Speed.unique {x : ℝ} (h : Speed A X x) : Slope A x = X := by
  ext i j
  exact (h i j).deriv

theorem Speed.congr {x : ℝ} (h : Speed A X x) (e : B =ᶠ[𝓝 x] A) : Speed B X x :=
  fun i j => (h i j).congr_of_eventuallyEq (by filter_upwards [e] with y hy; rw [hy])

theorem Speed.add {x : ℝ} (h : Speed A X x) (k : Speed B Y x) :
    Speed (fun y => A y+B y) (X+Y) x := fun i j => (h i j).add (k i j)

theorem regular_of {A' : Curve α} (h : ∀ᶠ x in 𝓝 (0:ℝ), Speed A (A' x) x)
    (k : Speed A' Y 0) : Regular A (A 0) (A' 0) Y := by
  have he : Slope A =ᶠ[𝓝 0] A' := h.mono fun _ hx => hx.unique
  exact ⟨rfl,he.self_of_nhds,by filter_upwards [h,he] with x hx e; rwa [e],k.congr he⟩

theorem Regular.speed (h : Regular A K X Y) : Speed A X 0 := by
  rw [← h.2.1]; exact h.2.2.1.self_of_nhds

theorem Regular.fixed (K : M α) : Regular (fun _ => K) K 0 0 :=
  regular_of (A' := fun _ => 0) (Eventually.of_forall (fun _ => Speed.fixed K _)) (Speed.fixed _ _)

theorem Regular.mul (h : Regular A K X Y) (k : Regular B P U W) :
    Regular (fun x => A x * B x) (K*P) (X*P+K*U) (Y*P+(2:ℝ) • (X*U)+K*W) := by
  have h₁ := (h.2.2.2.mul k.speed).add (h.speed.mul k.2.2.2)
  rw [h.1,k.1,h.2.1,k.2.1,show Y*P+X*U+(X*U+K*W) = Y*P+(2:ℝ) • (X*U)+K*W by
    rw [two_smul]; abel] at h₁
  have he := regular_of (A := fun x => A x*B x)
    (A' := fun x => Slope A x*B x+A x*Slope B x)
    (by filter_upwards [h.2.2.1,k.2.2.1] with x hx hy; exact hx.mul hy) h₁
  simpa only [h.1,k.1,h.2.1,k.2.1] using he

theorem Regular.neg (h : Regular A K X Y) : Regular (fun x => -A x) (-K) (-X) (-Y) := by
  have he := regular_of (A := fun x => 0-A x) (A' := fun x => 0-Slope A x)
    (by filter_upwards [h.2.2.1] with x hx; exact (Speed.fixed _ _).sub hx)
    ((Speed.fixed _ _).sub h.2.2.2)
  simpa only [h.1,h.2.1,zero_sub] using he

theorem Regular.add (h : Regular A K X Y) (k : Regular B P U W) :
    Regular (fun x => A x+B x) (K+P) (X+U) (Y+W) := by
  have he := regular_of (A := fun x => A x+B x) (A' := fun x => Slope A x+Slope B x)
    (by filter_upwards [h.2.2.1,k.2.2.1] with x hx hy; exact hx.add hy)
    (h.2.2.2.add k.2.2.2)
  simpa only [h.1,h.2.1,k.1,k.2.1] using he

theorem Regular.inv (h : Regular A K X Y) (hu : IsUnit K.det) :
    Regular (fun x => (A x)⁻¹) K⁻¹ (-(K⁻¹*X*K⁻¹))
      ((2:ℝ) • (K⁻¹*X*K⁻¹*X*K⁻¹) - K⁻¹*Y*K⁻¹) := by
  rw [← h.1] at hu
  have hx := h.speed.inverse hu
  have h₁ := (Speed.fixed 0 0).sub ((hx.mul h.2.2.2).mul hx)
  simp only [zero_sub,h.1,h.2.1] at h₁
  have he := regular_of (A := fun x => (A x)⁻¹) (A' := fun x => -((A x)⁻¹*Slope A x*(A x)⁻¹))
    (by filter_upwards [h.speed.unit hu,h.2.2.1] with x hy hz; exact hz.inverse hy) h₁
  rw [h.1,h.2.1] at he
  rw [show (2:ℝ) • (K⁻¹*X*K⁻¹*X*K⁻¹) - K⁻¹*Y*K⁻¹ =
    -((-(K⁻¹*X*K⁻¹)*X+K⁻¹*Y)*K⁻¹+K⁻¹*X * -(K⁻¹*X*K⁻¹)) by
      rw [two_smul]; noncomm_ring]
  exact he

end Dyson.Core.Flight
