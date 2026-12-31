import BabaiDiameter.LogLog.SegmentLossBudget
import BabaiDiameter.LogLog.SegmentPale
import BabaiDiameter.LogLog.PackingTable

/-! Transferring the bounded-density state and its weighted displacement to the exact action. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

namespace Loss

theorem weighted {R f u : ℝ} (large : 10 ≤ R) (fp : 0 ≤ f)
    (cost : f/R^200*u ≤ 1) : 10*√f/R^250*√u ≤ 1/R := by
  have p : 0 < R := by linarith only [large]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at cost
  have h := sqrt_le_sqrt cost
  rw [Real.sqrt_mul fp,show R^200 = (R^100)^2 by rw [←pow_mul],Real.sqrt_sq (by positivity)] at h
  rw [div_mul_eq_mul_div,mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10))
    (by positivity : 0 ≤ R^250)).trans ?_
  rw [div_le_div_iff₀ (by positivity) p,one_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ R^100)) p.le).trans ?_
  rw [← pow_succ',←pow_succ]
  exact pow_le_pow_right₀ (by linarith only [large]) (by decide)

theorem small_error : 1/(s.R:ℝ) ≤ 1/s.W^2 := by
  have h := (pow_le_pow_right₀ s.W1 (show 2 ≤ 5 by decide)).trans (Active.word_room s)
  exact one_div_le_one_div_of_le (pow_pos s.Wp _) (h.trans
    (Real.rpow_le_self_of_one_le s.R1 (by norm_num)))

theorem fixed_error : 1/s.W^2 ≤ 1/16 :=
  one_div_le_one_div_of_le (by norm_num)
    ((by linarith only [s.W_large] : 16 ≤ s.W).trans (le_self_pow₀ s.W1 (by decide)))

theorem near (a : Segment x) (ρ : Matrix a.I a.I ℂ) (state : Quantum.State ρ)
    (cost : ν x*ρ.opNorm ≤ 1) :
    ∀ z ∈ x.balls.sets (s.R:ℝ),
      ((a.U z*a.W-a.W*a.M z)*CFC.sqrt ρ).frobeniusNorm ≤ 1/(s.R:ℝ) := by
  intro z hz
  exact (Bridge.root_frob ρ state _ (a.near z hz)).trans
    (weighted (by linarith only [Pale.mass s]) a.bp.le cost)

theorem trace_gap {I : Type} [Fintype I] [DecidableEq I] {ρ M : Matrix I I ℂ}
    (state : Quantum.State ρ) (uni : M ∈ unitaryGroup I ℂ)
    (small : ‖(ρ*M).trace‖ ≤ 1-1/64) :
    1/8 ≤ ((M-1)*CFC.sqrt ρ).frobeniusNorm := by
  apply le_of_sq_le_sq _ (frobeniusNorm_nonneg _)
  rw [Quantum.Stationary.move_sq state uni]
  linarith only [(Complex.re_le_norm _).trans small]

end Loss
end BabaiDiameter.LogLog.Bridge.Segment
