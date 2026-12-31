import BabaiDiameter.LogLog.Transition

/-! The inequalities forced by the absence of an elementary move. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Stage
open Real Vtlean.NonVN
open scoped Classical

variable {s : Scales} {cut : Cutoff s.a.A s.P} {M : ℝ} {x : Stage s}

structure Stalled (cut : Cutoff s.a.A s.P) (M : ℝ) (x : Stage s) : Prop where
  ready : x.Ready cut
  big : s.J ≤ x.b
  blocked : ¬ x.Free cut M

abbrev fLog (x : Stage s) (t : ℝ) := log ((x.balls.sets t).card:ℝ)
abbrev base (x : Stage s) := x.fLog 1
abbrev growth (x : Stage s) (t : ℝ) := log ((ball x.A t).card:ℝ)

theorem base_lower (x : Stage s) : x.b ≤ x.base :=
  log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,x.good.unit⟩))
    (Nat.cast_le.mpr (Finset.card_le_card x.unit))

theorem table (x : Stage s) {t : ℝ} (h : 1 ≤ t) : Admissible (x.balls.sets t) :=
  x.balls.admissible (zero_le_one.trans h) (x.unit.trans (x.balls.mono h)) x.good.generates

theorem word_growth (x : Stage s) {t : ℝ} (h : 0 ≤ t) : x.growth t ≤ x.fLog t :=
  log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_ball ..⟩))
    (Nat.cast_le.mpr (Finset.card_le_card (x.words h)))

namespace Stalled
variable (st : Stalled cut M x)
include st

theorem bound {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ (s.R:ℝ)^1201) :
    x.fLog t ≤ 1.001*x.b :=
  le_of_not_gt fun gain => st.blocked
    (jump st.big (zero_lt_one.trans_le lo) hi (x.table lo) (Finset.Subset.refl _) gain.le)

theorem power {t : ℝ} (lo : (s.R:ℝ) ≤ t) : x.fLog t ≤ x.b*t^(1/s.ℓ) :=
  le_of_not_gt fun gain => st.blocked
    (grow st.big lo (x.table (s.R1.trans lo)) (Finset.Subset.refl _) gain.le)

theorem low : x.growth s.R ≤ 2*x.b := by
  apply (x.word_growth s.Rp.le).trans
  exact (st.bound s.R1 (le_self_pow₀ s.R1 (by decide))).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (s.Jp.le.trans st.big))

theorem high : x.fLog ((s.R:ℝ)^1200) ≤ 1.001*x.base :=
  (st.bound (one_le_pow₀ s.R1) (pow_le_pow_right₀ s.R1 (by decide))).trans
    (mul_le_mul_of_nonneg_left x.base_lower (by norm_num))

theorem later {t : ℝ} (lo : (s.R:ℝ)^1200 ≤ t) :
    x.fLog t ≤ x.base*t^(1/s.ℓ) :=
  (st.power ((le_self_pow₀ s.R1 (by decide)).trans lo)).trans
    (mul_le_mul_of_nonneg_right x.base_lower
      (rpow_nonneg ((pow_nonneg s.Rp.le _).trans lo) _))

end Stalled
end BabaiDiameter.LogLog.Stage
