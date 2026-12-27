import BabaiDiameter.Escape.Quotient
import BabaiDiameter.Linear.Frequent

/-! The natural action data used for movement. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open Module OrbitSize Escape Real
variable {H K V G : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G]

def endHom (ρ : H →* (V ≃ₗ[K] V)) : H →* End K V where
  toFun x := (ρ x).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

noncomputable def matrices (ρ : H →* (V ≃ₗ[K] V)) :
    H →* Matrix (Fin (finrank K V)) (Fin (finrank K V)) K :=
  (LinearMap.toMatrixAlgEquiv (finBasis K V)).toMonoidHom.comp (endHom ρ)

theorem injective_matrices {ρ : H →* (V ≃ₗ[K] V)} (inj : Function.Injective ρ) :
    Function.Injective (matrices ρ) :=
  (LinearMap.toMatrixAlgEquiv (finBasis K V)).injective.comp
    (LinearEquiv.toLinearMap_injective.comp inj)

variable [Fintype K] [Fintype G]
structure Cover (p : H →* G) (ρ : H →* (V ≃ₗ[K] V)) : Prop where
  onto : Function.Surjective p
  center : p.ker = Subgroup.center H
  injective : Function.Injective ρ
  irreducible : Irreducible ρ
  high : 10^12 ≤ (finrank K V:ℝ)
  order : (finrank K V:ℝ)^2*log (Fintype.card K) ≤ 1000*log (Fintype.card G)
  root : ∃ t : H, p t ≠ 1 ∧ weight ρ t ≤ finrank K V/10^6

namespace Cover
variable {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)} (a : Cover p ρ)
include a

omit [FiniteDimensional K V] in
theorem degree : (finrank K V:ℝ) ≤ log (Fintype.card G) := by
  have l := Density.log_card_min (K:=K)
  have sq := mul_le_mul_of_nonneg_left l (sq_nonneg (finrank K V:ℝ))
  nlinarith only [a.order,sq,a.high]

omit [FiniteDimensional K V] in
noncomputable def quotient : G ≃* H ⧸ Subgroup.center H :=
  (QuotientGroup.quotientKerEquivOfSurjective p a.onto).symm.trans
    (QuotientGroup.quotientMulEquivOfEq a.center)

theorem faithful :
    ∃ d : ℕ, 0 < d ∧ d ≤ (finrank K V)^2 ∧
      ∃ σ : G →* Matrix (Fin d) (Fin d) K, Function.Injective σ := by
  have pos : 0 < finrank K V := Nat.cast_pos.mp (lt_of_lt_of_le
    (by norm_num : (0:ℝ) < 10^12) a.high)
  let : NeZero (finrank K V) := ⟨pos.ne'⟩
  have le := dim_bound (matrices ρ)
  rw [Fintype.card_fin] at le
  exact ⟨_,positive_dim _,le,(linearQuotient (matrices ρ)).comp a.quotient.toMonoidHom,
    (linear_faithful _ (injective_matrices a.injective)).comp a.quotient.injective⟩

theorem hit [Fintype H] [IsSimpleGroup G] (na : ¬ IsMulCommutative G) : Frequent G := by
  have ker : ρ.ker ≤ p.ker := by rw [(ρ.ker_eq_bot_iff).mpr a.injective]; exact bot_le
  obtain ⟨t,nt,rt⟩ := a.root
  exact frequent na a.onto nt rt (of_order a.irreducible a.onto ker a.high a.order)
    a.center.le ker

end Cover
end BabaiDiameter.Natural
