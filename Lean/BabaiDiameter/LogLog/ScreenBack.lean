import BabaiDiameter.Compare.Back
import BabaiDiameter.LogLog.ScreenTranslated

/-! One observation and the ideal estimate obtained by undoing its two multipliers. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open BabaiDiameter.Testing (Scale)
open Real Matrix HS Averaging
open Compare (part readout back effect back_avg effect_dot adj_norm undo score gain score_invariant score_close predictor)
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R B : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {μ : Law G} {k : G}

variable (h : Model (V.sets R) s.ε B M) (d : Shift T μ k R)
include h d

theorem average_op : (avg μ M).opNorm ≤ 1 := by
  rw [avg]
  exact opNorm_sum_smul_le (fun g _ => μ.mass_nonneg g)
    (μ.sum_mass_of_subset (fun _ hg => hg))
    (fun g hg => opNorm_le_one_of_unitary (h.laws.unitary _ (d.sub hg)))

theorem back_cost {y : G} (hy : y ∈ μ.support) (cost : γ.opNorm^2 ≤ B) :
    (back M γ μ k y).opNorm^2 ≤ B := by
  rw [back,readout,part,opNorm_unitary_mul (show (M k)ᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem (h.laws.unitary _ d.key)),
    opNorm_unitary_mul (show (M y)ᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem (h.laws.unitary _ (d.sub hy)))]
  apply le_trans (pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_mul_le_right (average_op h d) _) 2)
  rw [opNorm_unitary_mul (h.laws.unitary _ d.key)]
  exact cost

theorem back_norm {y : G} (hy : y ∈ μ.support) :
    (back M γ μ k y).frobeniusNorm = (part M γ μ k).frobeniusNorm := by
  rw [back,readout,adj_norm (h.laws.unitary _ d.key),adj_norm (h.laws.unitary _ (d.sub hy))]

theorem part_le (unit : γ.frobeniusNorm = 1) :
    (part M γ μ k).frobeniusNorm ≤ 1 :=
  (average_le (fun _ hy => h.laws.unitary _ (d.sub hy)) _).trans_eq
    ((h.laws.act d.key _).trans unit)

theorem gain_avg :
    μ.ex (fun y => gain γ (back M γ μ k y)) = 3*(part M γ μ k).frobeniusNorm^2 := by
  have e : μ.ex (fun y => (back M γ μ k y).frobeniusNorm^2) =
      (part M γ μ k).frobeniusNorm^2 := by
    rw [← μ.ex_const ((part M γ μ k).frobeniusNorm^2)]
    exact μ.ex_congr_support fun _ hy => congrArg (·^2) (back_norm h d hy)
  simp only [gain,Law.ex_sub,Law.ex_const_mul,e,← dot_avg,back_avg,effect_dot,square,
    Matrix.mul_assoc,← dot_adj,dot_self,part]
  ring

end BabaiDiameter.LogLog.Screen
