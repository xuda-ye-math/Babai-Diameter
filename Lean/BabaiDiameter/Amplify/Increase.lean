import BabaiDiameter.Amplify.Product

/-! An element of small rank gains at least one rank from a suitable short conjugate. -/
set_option autoImplicit false
namespace BabaiDiameter.Amplify
open Module Submodule Vtlean.NonVN Natural Mixing
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}

theorem increase (s : Spread ρ μ) (big : 10 ≤ (finrank K V:ℝ))
    {x y : H} (small : 4 * weight ρ x ≤ finrank K V) (pos : 1 ≤ weight ρ y) :
    ∃ g ∈ μ.support, weight ρ x + 1 ≤ weight ρ (x * (g*y*g⁻¹)) := by
  by_contra! no
  have le := μ.const_le_ex_support (c:=dim (fixedSpace ρ x)) (fun g hg =>
    show dim (fixedSpace ρ x) ≤ dim (act ρ g (moved ρ y) ⊓ moved ρ x) +
      dim (act ρ g (fixedSpace ρ y) ⊓ fixedSpace ρ x) from by
      have loss := no g hg
      have w : weight ρ (x * (g*y*g⁻¹)) ≤ weight ρ x := by
        unfold weight at loss ⊢
        exact Nat.cast_le.mpr (Nat.le_of_lt_succ (by exact_mod_cast loss))
      have b := product ρ x (g*y*g⁻¹)
      rw [moved_conj,fixed_conj] at b
      refine le_trans ?_ b
      linarith only [rank_nullity ρ x,rank_nullity ρ (x*(g*y*g⁻¹)),w])
  rw [μ.ex_add] at le
  have a := s (moved ρ y) (moved ρ x)
  have b := s (fixedSpace ρ y) (fixedSpace ρ x)
  have fx := eq_sub_of_add_eq' (rank_nullity ρ x)
  have fy := eq_sub_of_add_eq' (rank_nullity ρ y)
  rw [fx] at le
  rw [fx,fy] at b
  rw [show dim (moved ρ y) = weight ρ y from rfl,
    show dim (moved ρ x) = weight ρ x from rfl] at a
  have gap : 2 < (finrank K V-2 * weight ρ x:ℝ) * weight ρ y :=
    (by linarith only [big,small] : 2 < (finrank K V:ℝ)-2 * weight ρ x).trans_le
      (le_mul_of_one_le_right (by linarith only [big,small]) pos)
  linarith only [a,b,gap,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) (finrank K V))]


end BabaiDiameter.Amplify
