import BabaiDiameter.LogLog.Frame
import BabaiDiameter.LogLog.Estimates

/-! Generation in the original length, uniformly over all frames. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped Classical

namespace Scales
variable (s : Scales)

theorem XY : (s.a.X:ℝ) ≤ s.a.Y :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show (1:ℝ) ≤ 2 by norm_num)).trans
    (envelope_bounds s.a.x_ge).1

theorem Y2 : 2 ≤ (s.a.Y:ℝ) := (le_trans (by norm_num) s.a.x_ge).trans s.XY

theorem Y_power {n : ℕ} (h : (n:ℝ) ≤ s.ℓ) : (s.a.Y:ℝ)^n ≤ s.P := by
  rw [← log_le_log_iff (pow_pos s.Yp n) s.Pp,log_pow,s.logY]
  calc
    _ ≤ s.ℓ * s.W := mul_le_mul h
      (mul_le_of_le_one_right s.Wp.le (by linarith [log_two_lt_d9]))
      (mul_nonneg s.Wp.le (by linarith [log_two_gt_d9])) s.ℓp.le
    _ ≤ s.q^6 * s.W * s.ℓ := by
      rw [mul_comm s.ℓ]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left s.Wp.le (one_le_pow₀ s.q1)) s.ℓp.le
    _ ≤ _ := s.Plo

theorem generation_room {n : ℕ} (h : (n:ℝ) ≤ s.q) :
    s.short * (s.a.Y:ℝ)^n ≤ (s.P:ℝ)^6 := by
  have m : ((n+1:ℕ):ℝ) ≤ s.ℓ := by
    push_cast
    nlinarith only [h,s.large,s.q2]
  have le := s.Y_power m
  rw [pow_succ] at le
  have a := (mul_le_mul_of_nonneg_left s.Y2 (pow_nonneg s.Yp.le n)).trans le
  unfold short
  linarith only [mul_le_mul_of_nonneg_left a (pow_nonneg s.Pp.le 5)]

theorem wide_generation {n : ℕ} (h : (n:ℝ) ≤ s.q) :
    (s.P:ℝ)^6 * (s.a.Y:ℝ)^n ≤ (s.P:ℝ)^7 := by
  rw [pow_succ (s.P:ℝ) 6]
  exact mul_le_mul_of_nonneg_left (s.Y_power (h.trans s.q_le)) (pow_nonneg s.Pp.le 6)

end Scales

namespace Frame
variable {s : Scales} (f : Frame s)

abbrev inner := ((wordBalls s.a.A).restrict f.H).restrict f.U

theorem generates : Generating f.inner (f.inner.sets ((s.P:ℝ)^6)) ((s.P:ℝ)^6) s.a.Y :=
  Detection.generates ((s.a.section_le f.H.card_le_card_group Nat.card_pos).trans s.XY)
    (pow_nonneg s.Pp.le 6)

theorem control (e : Estimates) (h : (e.n:ℝ) ≤ s.q) :
    Controlled (wordBalls s.a.A) ((s.P:ℝ)^7) f.D := by
  obtain ⟨A,g,b⟩ := (e.generate s.Y2 f.generates).1
  let incl := f.H.subtype.comp f.U.subtype
  refine ⟨incl '' A,?_,?_⟩
  · rw [← MonoidHom.map_closure,g,← s.B_eq]
    unfold incl
    rw [← Subgroup.map_map,residual_subtype,residual_map,f.recovered]
  rintro _ ⟨x,hx,rfl⟩
  exact (wordBalls s.a.A).mono (s.wide_generation h)
    ((BallSystem.mem_restrict _).mp ((BallSystem.mem_restrict _).mp (b hx)))

end Frame
end BabaiDiameter.LogLog
