import BabaiDiameter.Mixing.Duration

/-! A common law controls all intersections, with an additive error before division by dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def Spread (ρ : H →* (V ≃ₗ[K] V)) (μ : Law H) : Prop :=
  ∀ U W, (finrank K V:ℝ) * μ.ex (fun g => dim (act ρ g U ⊓ W)) ≤ dim U * dim W + 1

def steps (n : ℕ) : ℕ := 8*(n^2+1)*(n+1)*n^4+1

theorem spread [Finite V] [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {ν : Law H}
    (pos : 0 < (finrank K V:ℝ)) (move : Moving ρ ν ((finrank K V:ℝ)^2+1)) :
    Spread ρ (run ν (steps (finrank K V))) := by
  intro U W
  have large : 8*((finrank K V:ℝ)^2+1)*(finrank K V+1:ℝ)*(finrank K V:ℝ)^4 <
      steps (finrank K V) := by
    unfold steps
    push_cast
    exact lt_add_one _
  have le := (score_le ρ U _ _ W).trans (sufficient move U _ large)
  unfold score at le
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  linarith only [le,mul_le_mul_of_nonneg_left (dim_le W) pos.le]

variable {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H} (s : Spread ρ μ)
include s

theorem Spread.inverse : Spread ρ (μ.map Inv.inv) := by
  intro U W
  rw [Law.ex_map,mul_comm (dim U)]
  simp only [exchange ρ _ U W,inv_inv,inf_comm U]
  exact s W U

theorem Spread.bound [FiniteDimensional K V] (U W : Submodule K V) :
    (finrank K V:ℝ) * μ.ex (fun g => dim (act ρ g U ⊓ W)) ≤ 2 * dim U * dim W := by
  by_cases u : finrank K U = 0
  · have eq := Submodule.finrank_eq_zero.mp u
    simp [eq]
  by_cases w : finrank K W = 0
  · have eq := Submodule.finrank_eq_zero.mp w
    simp [eq]
  have a : 1 ≤ dim U := by unfold dim; exact_mod_cast Nat.one_le_iff_ne_zero.mpr u
  have b : 1 ≤ dim W := by unfold dim; exact_mod_cast Nat.one_le_iff_ne_zero.mpr w
  linarith only [s U W,one_le_mul_of_one_le_of_one_le a b]


end BabaiDiameter.Mixing
