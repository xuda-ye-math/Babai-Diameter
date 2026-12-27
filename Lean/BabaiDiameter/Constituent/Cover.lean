import BabaiDiameter.Constituent.Extract
import BabaiDiameter.Constituent.Realize

/-! For a simple group the cover criterion needs a single small displacement and an order estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

open Assembly
open Real (log log_nonneg)

theorem cover [Fintype G] [IsSimpleGroup G] [Fintype K] [FiniteDimensional K V]
    (na : ¬ IsMulCommutative G) (onto : Function.Surjective π)
    (cen : π.ker ≤ Subgroup.center H) (le : ρ.ker ≤ π.ker)
    {x : H} (nx : π x ≠ 1) (small : Natural.weight ρ x ≤ 100)
    (order : 2*(finrank K V:ℝ)^2*log (Fintype.card K) ≤ 5*log (Nat.card G)) :
    Covered G := by
  obtain ⟨W,a,m,f,σ,k,irr,d,w⟩ := extract na onto le x
  apply realize na onto cen k irr nx (w.trans small)
  apply le_trans _ order
  have pos : 0 ≤ log (Fintype.card K) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr d) _) (by norm_num)) pos

end BabaiDiameter.Constituent
