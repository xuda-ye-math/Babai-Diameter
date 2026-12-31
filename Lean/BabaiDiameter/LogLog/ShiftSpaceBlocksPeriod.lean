import BabaiDiameter.LogLog.CycloMultiple
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Pi

/-! The polynomial common multiple kills every function on the permuted blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.BlockShift
open Finset Function Polynomial

variable {J M : Type} [AddCommGroup M] {R : ℕ}

theorem power_precomp (σ : Equiv.Perm J) (w : J → M) (n : ℕ) :
    ((LinearMap.funLeft ℤ M σ : Module.End ℤ (J → M)) ^ n) w = w ∘ (σ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
    rfl

theorem cancellation [Fintype J] (σ : Equiv.Perm J) (w : J → M)
    (small : Fintype.card J ≤ R) {f : ℤ[X]} (div : ∀ a : ℕ, 1 ≤ a → a ≤ R → X ^ a - 1 ∣ f) :
    ∑ j ∈ range (f.natDegree + 1), f.coeff j • (w ∘ (σ ^ j)) = 0 := by
  let T : Module.End ℤ (J → M) := LinearMap.funLeft ℤ M σ
  have zero : aeval T f w = 0 := by
    funext i
    let a := minimalPeriod σ i
    have pos : 1 ≤ a := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)
    have hi : a ≤ R := minimalPeriod_le_card.trans small
    have fix : (σ ^ a) i = i := by
      rw [Equiv.Perm.coe_pow]
      exact isPeriodicPt_minimalPeriod _ _
    obtain ⟨g, hg⟩ := div a pos hi
    rw [hg, map_mul, map_sub, map_pow, aeval_X, map_one, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self, Pi.sub_apply, Pi.zero_apply]
    rw [show ∀ v : J → M, (T ^ a) v = v ∘ (σ ^ a) from fun v => power_precomp σ v a,
      Function.comp_apply, fix, sub_self]
  rw [aeval_eq_sum_range, LinearMap.sum_apply] at zero
  apply Eq.trans _ zero
  apply sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, show (T ^ j) w = w ∘ (σ ^ j) from power_precomp σ w j]

end BabaiDiameter.LogLog.BlockShift
