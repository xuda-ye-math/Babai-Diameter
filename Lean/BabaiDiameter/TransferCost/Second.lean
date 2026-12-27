import BabaiDiameter.TransferCost.First

/-! Charging the soluble and semisimple terms with a small common coefficient. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
variable {H : Type u} [Group H] [Fintype H] [IsSimpleGroup H] {v : H → ℝ} {A : Finset H}
open Blocks Matrix
attribute [local irreducible] Length.stretch
variable {d : ℕ} {N : G → Matrix (Fin d) (Fin d) ℂ} {U τ : ℝ}

variable [Finite G]

theorem second (degree : Expenses.DegreeBound.{u} C) (cc : 1 ≤ C)
    (reg : Regime k X) (sz : log (Nat.card G) ≤ X)
    (c : Chart V r (Length.stretch X) N) (small : Commuting.Small V r (Length.stretch X) N τ)
    (lo : 0 ≤ τ) (hi : τ ≤ 1/20) : Charges V r (10^52*C*(log X^6*(1+d*τ^2))) := by
  have a : 1 ≤ log X := by linarith only [reg.log_high]
  rw [← mul_assoc]
  constructor
  · intro W w A u sub mem
    have h := Partitions.weighted reg sz c small lo hi W A u sub mem
    rw [Fintype.card_fin] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (by linarith only [cc]) (pow_le_pow_right₀ a (by decide))
      (by positivity) (by positivity)
  intro I F g f k j na u
  classical
  obtain ⟨D,p,n,l⟩ := u.restrict
  let : Fintype D := Fintype.ofFinite _
  have h := Partitions.product reg (Retention.restrict_size D sz) (c.restrict D)
    (small.restrict D) lo hi degree cc na l
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a (by decide : 5 ≤ 6)) (by positivity))
    (by positivity))

end BabaiDiameter.TransferCost
