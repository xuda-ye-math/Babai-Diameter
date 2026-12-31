import BabaiDiameter.LogLog.SegmentSmoothScale

/-! The exact action and the rank reserve supply the order estimates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

namespace Smooth

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

theorem logs (s : Scales) : log (2*(s.R:ℝ)^201) ≤ s.W^2 := by
  have j : s.J ≤ 2*s.W := s.Jhi.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right s.q2 s.ℓp.le).trans
      (by rw [← sq]; exact s.ℓpow (by decide))) (by norm_num))
  rw [log_mul (by norm_num) (pow_pos s.Rp _).ne',log_pow,Nat.cast_ofNat]
  change log 2+201*s.J ≤ s.W^2
  linarith only [log_two_lt_d9,j,s.W_large,mul_le_mul_of_nonneg_right s.W_large s.Wp.le]

theorem small (a : Segment x) (w : World s) :
    10^8*(Fintype.card a.I:ℝ)*log (2*s.W) ≤ x.base := by
  have h : log (2*s.W) ≤ s.q*s.ℓ := by
    rw [log_mul (by norm_num) s.Wp.ne',s.logW]
    linarith only [log_two_lt_d9,s.ℓ1,mul_le_mul_of_nonneg_right s.large s.ℓp.le]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^8 ≤ 10^45)
    (Nat.cast_nonneg _)) h (log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) s.W1))
    (by positivity)).trans (Loss.reserve a w)

theorem dimension (a : Segment x) (w : World s) : (Fintype.card a.I:ℝ) ≤ x.base := by
  apply le_trans _ (Loss.reserve a w)
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (n:=45) (by norm_num : (1:ℝ) ≤ 10))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le s.q1 s.ℓ1))

set_option maxRecDepth 4096 in
theorem available (a : Segment x) (w : World s) (σ : Matrix a.J a.J ℂ)
    (state : Quantum.State σ) (supp : a.W*a.Wᴴ*σ=σ)
    (cost : x.base*σ.opNorm ≤ (s.R:ℝ)^201)
    (leak : ∀ z ∈ x.balls.sets s.R,
      ((1-a.W*a.Wᴴ)*a.U z*CFC.sqrt σ).frobeniusNorm ≤ 1/(s.R:ℝ)^148)
    (coef : ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.05:ℝ)), z ≠ 1 →
      ‖(σ*a.U z).trace‖ ≤ 3*exp (-height s)) :
    Orders.Available (x.balls.dilate zero_le_one) s.W x.base := by
  have density : (Fintype.card a.I:ℝ)*σ.opNorm ≤ (s.R:ℝ)^201 :=
    (mul_le_mul_of_nonneg_right (dimension a w) (opNorm_nonneg _)).trans cost
  have le : s.W^300*1 ≤ (s.R:ℝ)^(0.05:ℝ) :=
    (fit s).trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num))
  obtain ⟨proj,rank⟩ := Transfer.projection a.W a.iso
  have dp : 1 ≤ (Fintype.card a.I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=a.I)
  exact Orders.extract (L:=(s.R:ℝ)^201) (x.balls.dilate zero_le_one) a.U a.uni _ σ
    proj state supp (Nat.cast_le.mpr rank.le) dp (Label.large w) (one_le_pow₀ s.R1)
    density (small a w) (logs s)
    (fun z hz => (leak z (x.balls.mono (le.trans (Detect.width_le s)) hz)).trans (precision s))
    (fun z hz nz => (coef z (x.balls.mono le hz) nz).trans (coefficient s))

end Smooth
end BabaiDiameter.LogLog.Bridge.Segment
