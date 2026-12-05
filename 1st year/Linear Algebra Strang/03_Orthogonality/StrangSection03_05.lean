import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Ring.Basic

/-! # Strang §3.5 — The Fast Fourier Transform
Fourth edition. Radix-two splitting and exact four-point Fourier arithmetic.
The four-point examples use Gaussian integers, which contain i.
-/
namespace Strang.Section03_05
open Matrix
open scoped Matrix

/-- The radix-two butterfly combines the even and odd evaluations at w². -/
theorem butterfly {R : Type*} [CommRing R] (w a b c d : R) :
    a + b*w + c*w^2 + d*w^3 = (a+c*w^2) + w*(b+d*w^2) ∧
    a + b*(-w) + c*(-w)^2 + d*(-w)^3 = (a+c*w^2) - w*(b+d*w^2) := by
  constructor <;> ring1

abbrev G := Zsqrtd (-1)
abbrev Mat4 := Matrix (Fin 4) (Fin 4) G
def imaginary : G := ⟨0, 1⟩

def fourier4 : Mat4 :=
  !![1, 1, 1, 1; 1, imaginary, -1, -imaginary;
    1, -1, 1, -1; 1, -imaginary, -1, imaginary]

def frequencyReversal : Mat4 := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]

/-- The four-point transform first separates even and odd indices, runs
two length-two transforms, then combines their outputs. -/
theorem fft4_factorization :
    let P : Mat4 := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
    let D : Mat4 := !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]
    let B : Mat4 := !![1, 0, 1, 0; 0, 1, 0, imaginary; 1, 0, -1, 0; 0, 1, 0, -imaginary]
    B * D * P = fourier4 := by
  decide +kernel

/-- Exercise 1. Squaring reverses frequencies with scale 4; the fourth power is 16I. -/
theorem exercise01 :
    fourier4 ^ 2 = (4 : G) • frequencyReversal ∧
    fourier4 ^ 4 = (16 : G) • (1 : Mat4) := by
  decide +kernel

/-- Exercises 7–8 and 9(a). Verify the inverse-transform answers by forward evaluation. -/
theorem exercises07_08_09a :
    fourier4 *ᵥ ![1, 0, 1, 0] = ![2, 0, 2, 0] ∧
    fourier4 *ᵥ ![0, 1, 0, 1] = ![2, 0, -2, 0] ∧
    fourier4 *ᵥ ![1, 0, 0, 0] = ![1, 1, 1, 1] := by
  decide +kernel

end Strang.Section03_05
