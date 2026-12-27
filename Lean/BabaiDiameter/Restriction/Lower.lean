import BabaiDiameter.Restriction.Index

/-! Restrictions to a subspace account for at least its proportional share
of the logarithm of the group order. -/
set_option autoImplicit false
namespace BabaiDiameter.Restriction
open Module Submodule OrbitSize Real
variable {H K V : Type*} [Group H] [Finite H] [Field K] [AddCommGroup V] [Module K V]
  {ρ : H →* (V ≃ₗ[K] V)}

theorem lower [Finite V] [FiniteDimensional K V] (irr : Irreducible ρ)
    (inj : Function.Injective ρ) (U : Submodule K V) :
    (finrank K U:ℝ)*log (Nat.card H) ≤ finrank K V * volume ρ U := by
  let f := fun W : Submodule K V =>
    (finrank K W:ℝ)*log (Nat.card H) - finrank K V * volume ρ W
  have cov (W : Submodule K V) (g : H) : f (W.map (ρ g).toLinearMap) = f W := by
    simp only [f,LinearEquiv.finrank_map_eq,volume_map]
  have sup (A B : Submodule K V) : f A + f B ≤ f (A ⊔ B) + f (A ⊓ B) := by
    have he := finrank_sup_add_finrank_inf_eq A B
    have eq : (finrank K (A ⊔ B : Submodule K V):ℝ) + finrank K (A ⊓ B : Submodule K V) =
        (finrank K A:ℝ) + finrank K B := by exact_mod_cast he
    have a := congrArg (fun r : ℝ => r * log (Nat.card H)) eq
    have b := mul_le_mul_of_nonneg_left (volume_submodular ρ A B)
      (Nat.cast_nonneg (α:=ℝ) (finrank K V))
    unfold f
    linarith only [a,b]
  have zero : f ⊥ ≤ 0 := by simp [f,volume,pointwise_bot]
  have top : f ⊤ ≤ 0 := by simp [f,volume,pointwise_top ρ inj]
  exact sub_nonpos.mp (maximum irr f cov sup zero top U)

end BabaiDiameter.Restriction
