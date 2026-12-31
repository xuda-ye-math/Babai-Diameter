import BabaiDiameter.LogLog.DepthLimitTower
import BabaiDiameter.LogLog.DepthLimitWeighted

/-! The dimension bound on a triangular commutator test is incompatible
with the prescribed number of tests. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Vtlean.NonVN
open scoped commutatorElement

private theorem count_tests {P : ℝ} {m i J : ℕ}
    (large : 10^10 ≤ P) (lo : 10^10*(32:ℝ)^J*log P ≤ m) (ij : i ≤ J)
    (count : (m:ℝ)*(1/(10*4^i))^2 ≤ 100000 * (2^i * log P)) : False := by
  have pos : 0 < log P := log_pos (by linarith only [large])
  rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)] at count
  apply lt_irrefl (m:ℝ)
  calc
    _ ≤ 100000 * (2^i * log P) * (10*4^i)^2 := count
    _ = 10^7 * 32^i * log P := by
      rw [mul_pow,pow_right_comm (4:ℝ),show (32:ℝ) = 2 * 4^2 by norm_num,mul_pow]
      ring
    _ < 10^10 * 32^i * log P := by gcongr <;> norm_num
    _ ≤ 10^10 * 32^J * log P := by gcongr; norm_num
    _ ≤ _ := lo

theorem tests {G : Type} [Group G] [Finite G] (F : Finset G) {P : ℝ}
    (large : 10^10 ≤ P) {m J : ℕ} (lo : 10^10*(32:ℝ)^J*log P ≤ m)
    (small : (4:ℝ)^J ≤ P) (a : Meter G) (dim : (a.dim:ℝ) ≤ P)
    (move : ∀ g ∈ ball F (P^20), g ≠ 1 → 1/10 ≤ a.cost g)
    (square : ∀ a : Meter G, ∀ L : Subgroup G, L.Normal → ∃ b : Meter G,
      b.dim = a.dim^2 ∧ (∀ x, (∀ z ∈ L, a.cost ⁅x,z⁆ = 0) → b.cost x = 0) ∧
      ∀ x, ∀ z ∈ L, a.cost ⁅x,z⁆ ≤ 4*b.cost x)
    (encode : ∀ a : Meter G, ∀ x y : Fin m → G, ∀ γ : ℝ, 0 < γ →
      (∀ j, γ ≤ a.cost ⁅x j,y j⁆) → (∀ i j, i < j → a.cost ⁅x i,y j⁆ = 0) →
      (m:ℝ)*γ^2 ≤ 100000 * log (a.dim:ℝ)) :
    Limit F P m J := by
  intro i ij C test x y short diag above
  have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ij).trans small
  obtain ⟨_,b,bound,vanish,detect⟩ := test_meter large a dim move square test h
  apply count_tests large lo ij
  refine le_trans (encode b x y _ (by positivity) ?_ fun j k hjk =>
    vanish _ (above j k hjk)) (mul_le_mul_of_nonneg_left bound (by norm_num))
  intro j
  apply detect _ _ (diag j)
  apply ball_mono (test_radius large h)
  exact ball_mono (by linarith only : 2*P^16 + 2*P^16 ≤ 4*P^16)
    ((wordBalls F).commutator (by positivity) (by positivity) (short j).1 (short j).2)

end BabaiDiameter.LogLog.Depth
