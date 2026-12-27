import BabaiDiameter.Diagonal.Split

/-! Simultaneous approximate diagonalization by induction on a dimension bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

open scoped Classical

theorem Approx.mono {f : α → Matrix I I ℂ} (h : Approx f ε) (le : ε ≤ D) : Approx f D := by
  obtain ⟨U,u,d,p,q⟩ := h
  exact ⟨U,u,d,p,fun x => (q x).trans le⟩

theorem simultaneous [Nonempty I] {f : α → Matrix I I ℂ}
    (tp : 0 < τ) (ep : 0 ≤ ε) (bp : 0 ≤ b)
    (n : ℕ) (dim : Fintype.card I ≤ n)
    (size : (n:ℝ)*ε ≤ b) (large : (n:ℝ)*τ ≤ D) (cost : a+n*(6*b^2) ≤ τ*ε)
    (h : Family f a) : Approx f (D+n*(b+b^2)) := by
  induction n generalizing I a with
  | zero => exact (Nat.not_le.mpr Fintype.card_pos dim).elim
  | succ n ih =>
    have le := (Nat.cast_le.mpr dim : (Fintype.card I:ℝ) ≤ _)
    have c : a ≤ τ*ε := (le_add_of_nonneg_right (by positivity)).trans cost
    rcases split h tp ep c ((mul_le_mul_of_nonneg_right le ep).trans size)
        ((mul_le_mul_of_nonneg_right le tp.le).trans large) with r|⟨U,u,p,j,k,o⟩
    · exact r.mono (le_add_of_nonneg_right (by positivity))
    have step : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by simp
    have sb := (mul_le_mul_of_nonneg_right step ep).trans size
    have lb := (mul_le_mul_of_nonneg_right step tp.le).trans large
    have cb : a+6*b^2+n*(6*b^2) ≤ τ*ε := by rw [Nat.cast_succ] at cost; linarith only [cost]
    let E := Equiv.sumCompl p
    have m := (Fintype.card_congr E).le.trans dim
    rw [Fintype.card_sum] at m
    have jl := Fintype.card_pos (α:={i // p i})
    have kl := Fintype.card_pos (α:={i // ¬p i})
    have g := (h.basis u).relabel E
    have z := combine g o (ih (by omega) sb lb cb (first g o))
      (ih (by omega) sb lb cb (second g o))
    apply Approx.basis u
    apply Approx.back E
    exact z.mono (by rw [Nat.cast_succ]; linarith)

end BabaiDiameter.Diagonal
