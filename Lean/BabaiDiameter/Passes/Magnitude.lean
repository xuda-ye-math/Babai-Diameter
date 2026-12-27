import BabaiDiameter.PrimitiveAction.Structure
import BabaiDiameter.Expenses.Degree
import BabaiDiameter.Bounds.SmallOrder

/-! The elementary logarithmic estimates for factors seen by a primitive action. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

theorem log_upper (big : 4 ≤ X) {d : ℕ} (le : (d:ℝ) ≤ 4*X) :
    log d^2 ≤ 4*log X^2 := by
  by_cases z : d = 0
  · rw [z,Nat.cast_zero,Real.log_zero]
    nlinarith only [sq_nonneg (log X)]
  have k : 1 ≤ (d:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr z)
  have u := log_le_log (by linarith : 0 < (d:ℝ)) (le.trans
    (by nlinarith only [big] : 4*X ≤ X^2))
  rw [log_pow,Nat.cast_ofNat] at u
  exact (pow_le_pow_left₀ (log_nonneg k) u 2).trans_eq (by ring)

theorem nonalt {C : ℝ} (b : Expenses.DegreeBound.{u} C) (c : 1 ≤ C)
    {L : Type u} [Group L] [Finite L] [IsSimpleGroup L] (na : ¬ IsMulCommutative L)
    (a : ¬ IsAlternatingCopy L) (big : 4 ≤ X) {d : ℕ} (le : (d:ℝ) ≤ 2*X)
    (h : Sections.Degree L d ∨ log (Nat.card L) ≤ 4*log d^2) :
    log (Nat.card L) ≤ 16*C*log X^2 := by
  have e := le_mul_of_one_le_left (sq_nonneg (log X)) c
  rcases h with m|m
  · have p : 0 < d := by obtain ⟨_,n,t,_⟩ := m; exact n.trans_le t
    have u := b L na a d p (m.mono (by nlinarith only [p]))
    have k := log_upper big (d:=2*d) (by push_cast; linarith only [le])
    rw [Nat.cast_mul,Nat.cast_ofNat] at k
    linarith only [u,mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ C),e,sq_nonneg (log X)]
  · linarith only [m,e,log_upper big (d:=d) (by linarith)]

end BabaiDiameter.Passes
