import BabaiDiameter.LogLog.PackingReductionFiber

/-! The logarithmic losses for the reduced quotient and the soluble table. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup
open scoped Classical

namespace PackingReduction
variable {s : Scales} {b : ℝ}

theorem loss (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) :
    s.ℓ^10*s.W^2 ≤ b/s.W^5 ∧ b/s.W^5 + b/s.W^5 ≤ b/s.W^4 := by
  obtain ⟨bp,lower⟩ := Depth.Initial.base huge big
  have pos := s.Wp
  have paid : s.W^8 ≤ b := by
    rw [← log_le_log_iff (by positivity) bp,log_pow,Nat.cast_ofNat,s.logW]
    linarith only [lower,s.ℓp]
  constructor
  · rw [le_div_iff₀ (by positivity),mul_assoc]
    apply le_trans _ paid
    exact (mul_le_mul_of_nonneg_right (s.ℓpow (n:=10) (by decide))
      (by positivity : 0 ≤ s.W^2*s.W^5)).trans_eq (by ring)
  · rw [← add_div,pow_succ' s.W 4,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [s.W_large] : 2 ≤ s.W) bp.le]

theorem twice (s : Scales) {t u : ℝ} (nn : 0 ≤ t)
    (mass : (1-1/(log s.P)^6)*t ≤ u) : t ≤ 2*u := by
  have two : 2 ≤ (log s.P)^6 :=
    (by linarith only [s.W_large,s.W_le_logP] : 2 ≤ log s.P).trans
      (le_self_pow₀ (by linarith only [s.W_large,s.W_le_logP]) (by decide))
  have ratio := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) two
  linarith only [mass,mul_le_mul_of_nonneg_right ratio nn]

theorem radii {x : Stage s} {cut : Cutoff s.a.A s.P} {M : ℝ} (st : x.Stalled cut M)
    {T : Finset x.f.Q} (sub : T ⊆ x.balls.sets ((s.R:ℝ)^1)) :
    Depth.diff T ⊆ x.balls.sets ((s.R:ℝ)^1170) ∧
    Depth.diff T ⊆ x.f.V.sets ((s.P:ℝ)^6) := by
  rw [pow_one] at sub
  have two : 2 ≤ (s.R:ℝ) := by
    have le : 1 ≤ log (s.R:ℝ) := s.J1
    linarith only [le,log_le_sub_one_of_pos s.Rp]
  have fit : (s.R:ℝ)+s.R ≤ (s.R:ℝ)^1170 := by
    apply le_trans _ (pow_le_pow_right₀ s.R1 (by decide : 2 ≤ 1170))
    rw [← two_mul,pow_two]
    exact mul_le_mul_of_nonneg_right two s.Rp.le
  have small : s.short+s.short ≤ (s.P:ℝ)^6 := by
    unfold Scales.short
    rw [pow_succ' (s.P:ℝ) 5]
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [s.P_large] : 4 ≤ (s.P:ℝ))
      (pow_nonneg s.Pp.le 5)]
  have pc := sub.trans (x.short cut st.ready s.RU)
  have sn : 0 ≤ s.short := zero_le_one.trans s.short_one
  constructor
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Depth.mem_diff.mp hz
    exact x.balls.mono fit (x.balls.diff s.Rp.le s.Rp.le (sub hu) (sub hv))
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Depth.mem_diff.mp hz
    exact x.f.V.mono small (x.f.V.diff sn sn (pc hu) (pc hv))

end PackingReduction
end BabaiDiameter.LogLog
