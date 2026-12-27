import BabaiDiameter.ClassSize.Separate
import BabaiDiameter.ClassSize.Saving

/-! Large commutator rank implies a drop in the logarithmic order of a
centralizer, by comparing the restrictions on three translates. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule Real OrbitSize Restriction
variable {H K V G : Type*} [Group H] [Group G] [Finite H] [Finite G]
  [Field K] [AddCommGroup V] [Module K V] [Fintype K] [FiniteDimensional K V]
  {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} {x : H}
  (irr : Irreducible ρ) (inj : Function.Injective ρ) (center : p.ker ≤ Subgroup.center H)
include irr inj center

theorem lift_log {v : V} (nv : v ≠ 0) (y : H) :
    log (cen y).index ≤ log (cen (p y)).index + 2*(finrank K V*log (Fintype.card K)) := by
  have le := log_le_log (Nat.cast_pos.mpr Subgroup.index_pos)
    (Nat.cast_le.mpr (lifts irr inj center nv y))
  have pos (J : Subgroup G) : 0 < (J.index:ℝ) := Nat.cast_pos.mpr Subgroup.index_pos
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (pos _).ne' (by positivity),
    log_pow,log_pow,Nat.cast_ofNat] at le
  exact le

variable (onto : Function.Surjective p)
include onto

theorem compare {m : ℕ} (u : Fin m → V) (g : H) (v : V) (nv : v ≠ 0)
    (dim : finrank K (triple (ρ x).toLinearMap (ρ (g*x*g⁻¹)).toLinearMap
      (span K (Set.range u))) = 3*m) :
    3*(m:ℝ)*log (Nat.card G) ≤ (finrank K V:ℝ)*(m*(finrank K V*log (Fintype.card K))+
      2*(log (cen (p x)).index + 2*(finrank K V*log (Fintype.card K)))) := by
  let : Finite V := finiteSpace K V
  let W := span K (Set.range u)
  have low := lower irr inj (triple (ρ x).toLinearMap (ρ (g*x*g⁻¹)).toLinearMap W)
  rw [dim,Nat.cast_mul,Nat.cast_ofNat] at low
  have up := (triple_volume ρ W x g).trans (add_le_add (span_volume ρ u)
    (mul_le_mul_of_nonneg_left (lift_log irr inj center nv x) (by norm_num)))
  have size := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ onto))
  exact (mul_le_mul_of_nonneg_left size (by positivity)).trans
    (low.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)))

theorem drop [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (high : 10^12 ≤ (finrank K V:ℝ))
    (size : 2*(finrank K V:ℝ)^2*log (Fintype.card K) ≤ 5*log (Nat.card G))
    (far : Far ρ x) :
    log (Nat.card (cen (p x))) ≤ (1-1/2^100)*log (Nat.card G) := by
  obtain ⟨m,fit,lo⟩ := parameters high
  obtain ⟨g,u,dim⟩ := independent na onto center high far fit
  have np : 0 < (finrank K V:ℝ) := by linarith only [high]
  let : Nontrivial V := Module.finrank_pos_iff.mp (Nat.cast_pos.mp np)
  obtain ⟨v,nv⟩ := exists_ne (0:V)
  have bp : 0 ≤ log (Nat.card G) := log_nonneg (by exact_mod_cast Nat.card_pos (α:=G))
  exact centralizer (savings np bp size (Nat.cast_nonneg _) lo
    (compare irr inj center onto u g v nv dim))

end BabaiDiameter.ClassSize
