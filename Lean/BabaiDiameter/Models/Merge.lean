import BabaiDiameter.Models.Commutators
import BabaiDiameter.Foundations.Balls
import BabaiDiameter.Foundations.Conjugates

/-! Word length and error accounting for a balanced tree of nontrivial commutators. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Finset
open scoped Matrix.Norms.L2Operator commutatorElement
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {A : Finset G} {U : UnitaryAction G I} {ι : Type*} {E : ι → Matrix I I ℂ}
  {H K L R b : ℝ} {j : ℕ}

noncomputable def mergeRadius (H R : ℝ) (j : ℕ) : ℝ := 4^j * (R + 2*H) - 2*H

noncomputable def mergeError (L b : ℝ) (j : ℕ) : ℝ := 4^j * (b + 8*L) - 8*L

theorem mergeRadius_mono (hp : 0 ≤ H) (rp : 0 ≤ R) : Monotone (mergeRadius H R) := by
  intro i j le
  unfold mergeRadius
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 4) le) (by positivity : 0 ≤ R + 2*H)) _

theorem mergeRadius_step (H R : ℝ) (j : ℕ) :
    4 * mergeRadius H R j + 4 * H ≤ mergeRadius H R (j+1) + (-2 * H) := by
  unfold mergeRadius
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem commutator_word {x y g : G} (hp : 0 ≤ H) (rp : 0 ≤ R)
    (hx : x ∈ ball A R) (hy : y ∈ ball A R) (hg : g ∈ ball A H) :
    ⁅x,g*y*g⁻¹⁆ ∈ ball A (4*R + 4*H) := by
  have z := (wordBalls A).conjugate hp rp hg hy
  exact ball_mono (by linarith : 2*R+2*(2*H+R) ≤ 4*R+4*H)
    ((wordBalls A).commutator rp (by positivity) hx z)

end BabaiDiameter
