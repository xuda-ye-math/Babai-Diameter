import BabaiDiameter.Detection.Second
import BabaiDiameter.Detection.Residual
import BabaiDiameter.Detection.Restriction
import BabaiDiameter.Reduction.Nonalternating

/-! Uniform degree estimate needed for the nonalternating factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset
variable {t U R D : ℝ}

universe u

def DegreeBound (C : ℝ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    ¬ IsMulCommutative G → ¬ IsAlternatingCopy G →
    ∀ d : ℕ, 0 < d → Sections.Degree G (2*d^2) →
      log (Nat.card G) ≤ C * log (2*d)^2

theorem upper {G : Type u} [Group G] [Finite G] [IsSimpleGroup G] (bound : DegreeBound.{u} C)
    (na : ¬ IsMulCommutative G) (dp : 0 < d)
    (h : Sections.Degree G (2*d^2)) :
    ¬ IsAlternatingCopy G → log (Nat.card G) ≤ C * log (2*d)^2 :=
  fun other => bound G na other d dp h

theorem factorial (n : ℕ) : log (Nat.factorial n) ≤ n * log (n+1 : ℝ) := by
  have e := (Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left (Nat.le_succ n) n)
  have t := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_le.mpr e)
  rwa [Nat.cast_pow,log_pow,Nat.cast_succ] at t

end BabaiDiameter.Expenses
