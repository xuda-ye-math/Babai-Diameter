import BabaiDiameter.Mixing.Score
import BabaiDiameter.Mixing.Grid

/-! A decreasing maximum and a penalty with a unique near-maximal dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
variable [Finite V]
variable (ρ : H →* (V ≃ₗ[K] V)) (U : Submodule K V) (μ : Law H) (i : ℕ)
  (W : Submodule K V)

noncomputable def best := (Restriction.maximize (score ρ U μ i)).choose

noncomputable def peak := score ρ U μ i (best ρ U μ i)

theorem score_le : score ρ U μ i W ≤ peak ρ U μ i :=
  (Restriction.maximize (score ρ U μ i)).choose_spec.1 W

theorem peak_nn : 0 ≤ peak ρ U μ i := (score_bot ρ U μ i).symm.le.trans (score_le _ _ _ _ _)

theorem peak_mono {j : ℕ} (ij : i ≤ j) : peak ρ U μ j ≤ peak ρ U μ i := by
  apply le_trans _ (score_le _ _ _ _ (best ρ U μ j))
  change score _ _ _ _ _ ≤ _
  unfold score
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij) (dim_nn _)) _

theorem peak_step (ν : Law H) : peak ρ U (convolve ν μ) i ≤ peak ρ U μ i := by
  unfold peak
  rw [score_step]
  exact ν.ex_le_const fun _ => score_le _ _ _ _ _

theorem mesh [FiniteDimensional K V] :
    ∃ j ≤ finrank K V, ∀ A B, peak ρ U μ j - 1/4 ≤ score ρ U μ j A →
      peak ρ U μ j - 1/4 ≤ score ρ U μ j B → finrank K B ≤ finrank K A := by
  exact grid (finrank K V) (fun W : Submodule K V => finrank K W) (fun W => W.finrank_le)
    (fun W => (finrank K V:ℝ)^3 * μ.ex (fun g => dim (act ρ g U ⊓ W)) -
      (finrank K V:ℝ)^2 * dim U * dim W) (peak ρ U μ) (score_le ρ U μ)


end BabaiDiameter.Mixing
