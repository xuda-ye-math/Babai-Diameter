import BabaiDiameter.Diagonal.Simultaneous
import BabaiDiameter.Diagonal.Precision

/-! Diagonalization at the precision required for the local action on blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

theorem estimate [Nonempty I] {Y : ℝ} (big : 10 ≤ Y) (size : (Fintype.card I:ℝ) ≤ Y)
    {f : α → Matrix I I ℂ} (p : Family f (2*tiny Y 1000)) :
    Approx f (tiny Y 340) := by
  have h : 1 ≤ Y := by linarith
  have t : 2 ≤ Y := by linarith
  have c : 2*tiny Y 1000 + (Fintype.card I:ℝ)*(6*tiny Y 610^2) ≤
      tiny Y 360*tiny Y 620 := by
    rw [tiny_mul,tiny_sq]
    apply budget h t (absorb h t (by decide))
    exact (mul_le_mul_of_nonneg_left
      (absorb h (m:=990) (show (6:ℝ) ≤ Y by linarith) (by decide))
      (Nat.cast_nonneg _)).trans (absorb h size (by decide))
  have z := simultaneous (positive h 360) (positive h 620).le (positive h 610).le
    (Fintype.card I) le_rfl (absorb h size (by decide)) (absorb h size (m:=350) (by decide)) c p
  apply z.mono
  apply budget h t (tiny_le h (by decide))
  have e : tiny Y 610 + tiny Y 610^2 ≤ tiny Y 600 := by
    rw [tiny_sq]
    exact budget h t (tiny_le h (by decide)) (tiny_le h (by decide))
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans (absorb h size (by decide))

end BabaiDiameter.Diagonal
