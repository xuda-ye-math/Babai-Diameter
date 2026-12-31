import BabaiDiameter.LogLog.SegmentPayScale

/-! The very same centralizer is affordable, including the halving of
its logarithmic size when passing to the next state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Matrix Screen
open scoped Classical

namespace Pay

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P} {u : ℝ} {k : ℕ}

theorem short (st : x.Stalled cut s.count)
    (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ)) :
    x.balls.sets (s.W^300*u) ⊆ x.f.V.sets ((s.P:ℝ)^100) := by
  have reach := (room.trans (rpow_le_self_of_one_le s.R1 (by norm_num))).trans
    (le_self_pow₀ s.R1 (by decide : (1200:ℕ) ≠ 0))
  exact (x.balls.mono reach).trans ((Active.short_six st).trans
    (x.f.V.mono (pow_le_pow_right₀ s.P1 (by decide))))

theorem fraction (r : Rates s) (low : s.ℓ ≤ k) : 2*(10^260*r.A*k) ≤ (k:ℝ)^3 := by
  have h := r.Aq.trans (s.q_le.trans low)
  have b : 2*10^260 ≤ r.A := by
    apply le_trans _ (r.big (by decide : 261 ≤ 600))
    rw [pow_succ' (10:ℝ) 260]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [← mul_assoc,← mul_assoc,pow_succ (k:ℝ) 2,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (b.trans h) h r.pos.le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

set_option maxRecDepth 4096 in
theorem cost (r : Rates s) (st : x.Stalled cut s.count) (low : s.ℓ ≤ k) {C : ℝ}
    (mass : x.base/(10^260*r.A*k) ≤ C) :
    fee x.b (C/2) ≤ r.A*log k := by
  have kp := s.ℓp.trans_le low
  have pos := mul_pos (mul_pos (by positivity : (0:ℝ)<10^260) r.pos) kp
  have cp := (div_pos (Active.baseP st) pos).trans_le mass
  have b := budget r low
  have lp := r.pos.trans_le b
  have le : x.b ≤ C/2*exp (3*log k) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log kp]
    apply (x.base_lower.trans ((div_le_iff₀ pos).mp mass)).trans
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (fraction r low)
      (by positivity : 0 ≤ C/2))
    rw [← mul_assoc (C/2) 2,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (fee_le (s.Jp.trans_le st.big) (by positivity) (by positivity) le).trans
  linarith only [b,r.high,mul_le_mul_of_nonneg_right r.high lp.le]

end Pay
end BabaiDiameter.LogLog.Bridge
