import BabaiDiameter.LogLog.LowRates
import BabaiDiameter.LogLog.LowGrid
import BabaiDiameter.LogLog.LowFailure

/-! Radius for the trace test. Its working domain stays within the
radius used to estimate the loss when a test fails. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

@[irreducible] def samples (t : ℝ) := (L t)^(10^17:ℕ)

def fieldSize (t : ℝ) := (Y t)^2*Y t^300
@[irreducible] def sampleBall (t : ℝ) := fieldSize t*(samples t:ℝ)^1500
@[irreducible] def zone (t : ℝ) := (samples t:ℝ)^20000*sampleBall t

set_option maxRecDepth 12000
namespace Span
variable (u : Span s t)
include u

theorem Ylo : 2*(L t:ℝ)^2 ≤ Y t := by
  apply (mul_le_mul_of_nonneg_right (by linarith only [u.lob] : 2 ≤ (L t:ℝ))
    (sq_nonneg _)).trans
  rw [← pow_succ']
  unfold Y
  exact pow_le_pow_right₀ u.Lp (by decide)

theorem y1 : 1 ≤ Y t := u.Lp.trans u.LY

theorem sy : (Y t)^2 ≤ samples t := by
  unfold samples Y
  rw [← pow_mul,Nat.cast_pow]
  exact pow_le_pow_right₀ u.Lp (by decide)

theorem ys : Y t ≤ samples t :=
  (le_self_pow₀ u.y1 (by decide)).trans u.sy

theorem many : 10^40 ≤ samples t := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_ofNat]
  exact (by linarith only [u.lob] : 10^40 ≤ (L t:ℝ)).trans (u.LY.trans u.ys)

theorem sample1 : 1 ≤ (samples t:ℝ) := u.y1.trans u.ys

theorem ly1 : 1 ≤ fieldSize t :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ u.y1) (one_le_pow₀ u.y1)

theorem fp : 0 < fieldSize t := zero_lt_one.trans_le u.ly1

theorem fields : fieldSize t ≤ sampleBall t := by
  unfold sampleBall
  exact le_mul_of_one_le_right u.fp.le (one_le_pow₀ u.sample1)

theorem test_dom : sampleBall t ≤ zone t := by
  unfold zone
  exact le_mul_of_one_le_left (u.fp.le.trans u.fields) (one_le_pow₀ u.sample1)

theorem zp : 1 ≤ zone t := u.ly1.trans (u.fields.trans u.test_dom)

theorem zone_upper : zone t ≤ (samples t:ℝ)^30000 := by
  unfold zone sampleBall fieldSize
  have a := u.sample1
  have b := u.y1
  have sp := zero_lt_one.trans_le a
  have yp := zero_lt_one.trans_le b
  calc
    _ ≤ (samples t:ℝ)^20000*((samples t:ℝ)^2*(samples t:ℝ)^300*(samples t:ℝ)^1500) := by
      have := u.ys
      gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ a (by decide)

theorem roomier : (samples t:ℝ)^31000 ≤ reach t := by
  unfold samples reach
  rw [Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ u.Lp (by decide)

theorem zv : zone t ≤ reach t := u.zone_upper.trans
  ((pow_le_pow_right₀ u.sample1 (by decide)).trans u.roomier)

theorem ample : 2*(zone t+2)*L t ≤ reach t := by
  have d : 6 ≤ (samples t:ℝ) :=
    (by linarith only [u.lob] : 6 ≤ (L t:ℝ)).trans (u.LY.trans u.ys)

  have a := zero_lt_one.trans_le u.zp
  apply le_trans _ u.roomier
  calc
    _ ≤ ((samples t:ℝ)*((samples t:ℝ)^30000))*samples t :=
      mul_le_mul ((by linarith only [u.zp] : 2*(zone t+2) ≤ 6*zone t).trans
        (mul_le_mul d u.zone_upper a.le (Nat.cast_nonneg _)))
          (u.LY.trans u.ys) (lp _).le (by positivity)
    _ ≤ _ := by
      rw [← pow_succ',← pow_succ]
      exact pow_le_pow_right₀ u.sample1 (by decide)

theorem inside : reach t ≤ extent t :=
  (le_mul_of_one_le_right u.reach_pos.le (one_le_pow₀ u.y1)).trans u.cap

theorem room_samples : (samples t:ℝ)^1000 ≤ Q t :=
  (pow_le_pow_right₀ u.sample1 (by decide)).trans (u.roomier.trans (u.inside.trans u.scale))

theorem highprec : (Y t)^1000 ≤ (samples t:ℝ)^970 := by
  apply le_trans _ (pow_le_pow_left₀ (sq_nonneg _) u.sy 970)
  rw [← pow_mul]
  exact pow_le_pow_right₀ u.y1 (by decide)

end Span
end Low
end BabaiDiameter.LogLog
