import BabaiDiameter.Passes.Inputs
import BabaiDiameter.Passes.Magnitude

/-! One exponent works simultaneously for all actions and factors below a fixed size. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

theorem outer_le {b a : ℕ} (outer : OuterIndex.{u} b) (large : 6 ≤ X) (fit : 2*b+1 ≤ a)
    {L : Type u} [Group L] [Finite L] [IsSimpleGroup L] (na : ¬ IsMulCommutative L)
    (sz : log (Nat.card L) ≤ X) : 3*((inn L).index:ℝ) ≤ X^a := by
  have k := outer L na
  have t : 0 ≤ 2+log (Nat.card L) := by linarith only [card_log L]
  have h : 2+log (Nat.card L) ≤ X^2 := by nlinarith only [large,sz]
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ X) fit)
  rw [pow_succ',pow_mul]
  exact mul_le_mul (by linarith) (k.trans (pow_le_pow_left₀ t h b))
    (by positivity) (by linarith)

theorem uniform {C : ℝ} {b : ℕ} (degree : Expenses.DegreeBound.{u} C)
    (c : 1 ≤ C) (outer : OuterIndex.{u} b) :
    ∃ a : ℕ, ∀ X : ℝ, 6 ≤ X → Estimates.{u} X (X^a) := by
  obtain ⟨j,poly⟩ := alternating_branch_uniform.{u}
  let a := 2*b+1+2*j+2+⌈10^17*Real.sqrt (16*C)⌉₊
  refine ⟨a,fun X large => ?_⟩
  have xp : 1 ≤ X := by linarith
  have k : 10^17*Real.sqrt (16*C) ≤ (a:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold a; omega))
  refine ⟨?_,fun _ _ _ _ na sz => outer_le outer large (by unfold a; omega) na sz,?_⟩
  · exact (show 6*X ≤ X^2 by nlinarith).trans (pow_le_pow_right₀ xp (by unfold a; omega))
  intro L _ _ _ na sz d le h
  by_cases alt : IsAlternatingCopy L
  · obtain ⟨n,hn,⟨e⟩⟩ := alt
    intro T gen
    have u := Nat.cast_le (α:=ℝ) |>.mpr (poly L n hn e T gen)
    have m : (scale (Nat.card L):ℝ) ≤ X^2 := by
      apply (Nat.ceil_lt_add_one (card_log L)).le.trans
      nlinarith only [large,sz]
    rw [Nat.cast_pow] at u
    apply u.trans
    apply le_trans (pow_le_pow_left₀ (by positivity) m _)
    rw [← pow_mul]
    exact pow_le_pow_right₀ xp (by unfold a; omega)
  exact small_limit na xp (by positivity) (nonalt degree c na alt (by linarith) le h) k

end BabaiDiameter.Passes
