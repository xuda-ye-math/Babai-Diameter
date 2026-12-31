import BabaiDiameter.LogLog.BridgeActiveRoom

/-! The entropy increment between the two path radii. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN Matrix
open scoped Classical

namespace Bridge.Active
variable {s : Scales} {cut : Cutoff s.a.A s.P} {M : ℝ} {x : Stage s}

def increment (x : Stage s) : ℝ :=
  x.fLog ((s.R:ℝ)^1154) - x.fLog ((s.R:ℝ)^1134)

theorem fLog_mono (x : Stage s) {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ t) :
    x.fLog r ≤ x.fLog t :=
  log_le_log (Nat.cast_pos.mpr (x.balls.positive hr)) (Nat.cast_le.mpr (Finset.card_le_card (x.balls.mono h)))

theorem upper (st : x.Stalled cut M) : increment x ≤ x.base := by
  have lo : x.base ≤ x.fLog ((s.R:ℝ)^1134) :=
    fLog_mono x zero_le_one (one_le_pow₀ s.R1)
  have hi : x.fLog ((s.R:ℝ)^1154) ≤ 1.001*x.base :=
    (fLog_mono x (pow_nonneg s.Rp.le _) (pow_le_pow_right₀ s.R1
      (by decide : 1154 ≤ 1200))).trans st.high
  have hp : 0 ≤ x.base := Records.log_nat _
  unfold increment
  linarith only [lo,hi,hp]

theorem lower_of_gap (w : World s) (st : x.Stalled cut M) {r t : ℝ}
    (r1 : 1 ≤ r) (gap : 4*r ≤ t) (top : t ≤ (s.U:ℝ)) : log 2 ≤ x.fLog t - x.fLog r := by
  have rp := zero_lt_one.trans_le r1
  have cover : 2*r ≤ (s.U:ℝ) :=
    (show 2*r ≤ t by linarith only [rp,gap]).trans top
  have miss : ¬ ∀ g, g ∈ x.balls.sets (2*r) :=
    fun h => w.exclude x.f (fun g => x.short cut st.ready cover (h g))
  have a := doubling x.balls rp (x.table r1) miss gap
  have b : ((2*(x.balls.sets r).card:ℕ):ℝ) ≤ (x.balls.sets t).card := Nat.cast_le.mpr a
  rw [Nat.cast_mul,Nat.cast_ofNat] at b
  have sm : 0 < ((x.balls.sets r).card:ℝ) := Nat.cast_pos.mpr (x.balls.positive rp.le)
  have l := log_le_log (mul_pos (by norm_num) sm) b
  rw [log_mul (by norm_num) sm.ne'] at l
  exact le_sub_iff_add_le.mpr l

theorem lower (w : World s) (st : x.Stalled cut M) : log 2 ≤ increment x := by
  unfold increment
  refine lower_of_gap w st (one_le_pow₀ s.R1) ?_
    ((pow_le_pow_right₀ s.R1 (by decide : 1154 ≤ 1201)).trans s.U_covers)
  apply (mul_le_mul_of_nonneg_right (rad_four s) (pow_nonneg s.Rp.le _)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ s.R1 (by decide)

end Bridge.Active

end BabaiDiameter.LogLog
