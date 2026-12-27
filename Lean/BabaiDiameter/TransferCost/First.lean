import BabaiDiameter.TransferCost.Bound
import BabaiDiameter.Motion.Critical

/-! Charging all short soluble subsets and semisimple products using the displacement estimate. -/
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

theorem first (degree : Expenses.DegreeBound.{u} C) (cc : 1 ≤ C)
    (reg : Regime k X) (sz : log (Nat.card G) ≤ X)
    (c : Chart V r (Length.stretch X) N)
    (move : ∀ x, Within V r (Length.stretch X) 200 x → x ≠ 1 →
      Motion.kappa d ≤ (N x-1).frobeniusNorm^2) :
    Charges V r (10^52*C*d) := by
  constructor
  · intro W w A a sub mem
    have h := Partitions.unweighted reg sz c W A a sub mem
    rw [Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [cc]) (by positivity))
  intro I F g f k j na u
  classical
  obtain ⟨D,p,n,l⟩ := u.restrict
  let : Fintype D := Fintype.ofFinite _
  have m (x : D) (hx : Within (V.restrict D) r (Length.stretch X) 200 x) (ne : x ≠ 1) :
      Motion.kappa (Fintype.card (Fin d)) ≤ (N x.val-1).frobeniusNorm^2 := by
    rw [Fintype.card_fin]
    exact move _ (V.mem_restrict.mp hx) (fun e => ne (Subtype.ext e))
  have h := Expenses.first degree cc reg (Retention.restrict_size D sz) na (c.restrict D) m l
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [cc]) (by positivity))

end BabaiDiameter.TransferCost
