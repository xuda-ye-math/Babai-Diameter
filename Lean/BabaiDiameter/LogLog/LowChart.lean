import BabaiDiameter.LogLog.LowDimension
import BabaiDiameter.LogLog.LocalRadical

/-! Parameters for soluble sections of a small alphabet in either model. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

def depth (t : ℝ) := ⌈(10^11:ℝ) * log (L t)⌉₊
@[irreducible] def Y (t : ℝ) := (L t:ℝ)^(10^15:ℕ)
@[irreducible] def reach (t : ℝ) := (L t:ℝ)^(10^80:ℕ)

namespace Span
variable (u : Span s t)
include u

theorem cost : (4:ℝ)^(depth t) ≤ Y t := by
  have l : 1 ≤ log (L t) := by linarith only [u.land,ll t]
  have m := Nat.ceil_lt_add_one (by linarith only [l] : 0 ≤ 10^11 * log (L t))
  have p := lp t
  unfold depth Y
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 4))
    (Nat.cast_nonneg (α:=ℝ) ⌈10^11 * log (L t)⌉₊),m,l]

theorem LY : (L t:ℝ) ≤ Y t := by
  unfold Y
  exact le_self_pow₀ u.Lp (by decide)

theorem Y2 : (L t:ℝ)^2 ≤ Y t := by
  unfold Y
  exact pow_le_pow_right₀ u.Lp (by decide)

theorem largeY : 10^10 ≤ Y t := (by linarith only [u.lob] : 10^10 ≤ (L t:ℝ)).trans u.LY

theorem reach_lower : (L t:ℝ) ≤ reach t := by
  unfold reach
  exact le_self_pow₀ u.Lp (by decide)

theorem reach_pos : 0 < reach t := (lp t).trans_le u.reach_lower

theorem cap : reach t * Y t^300 ≤ extent t := by
  unfold reach Y extent
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ u.Lp (by decide)

theorem prec : Y t^1000 ≤ Q t := by
  apply le_trans _ u.scale
  unfold Y extent
  rw [← pow_mul]
  exact pow_le_pow_right₀ u.Lp (by decide)

set_option maxRecDepth 8192 in
theorem chart (h : Low x) (z : Compression x t) :
    Blocks.Chart (wordBalls x.A) (reach t) (Y t) z.M := by
  have sub : (wordBalls x.A).sets (reach t*Y t^300) ⊆ table x t := ball_mono u.cap
  have y := (lp _).trans_le u.LY
  have prec : 1/(Q t)^9 ≤ Diagonal.tiny (Y t) 1000 := by
    unfold Diagonal.tiny
    apply one_div_le_one_div_of_le _ (u.prec.trans (le_self_pow₀ u.q1 (by decide : 9 ≠ 0)))
    exact pow_pos y _
  exact ⟨u.largeY,u.reach_pos.le,by
      rw [Fintype.card_fin]
      exact le_trans (by linarith only [z.size h u,z.dp]) u.Y2,
    z.model.restrict sub ((wordBalls x.A).one (mul_nonneg u.reach_pos.le (pow_nonneg y.le _)))
      (fun _ a => mem_ball_inv a) prec,z.sep.mono sub le_rfl⟩

theorem volume_limit (h : Low x) {a : ℝ} (le : a ≤ extent t) : x.growth a ≤ L t :=
  (log_le_log (word_pos x a)
    (Nat.cast_le.mpr (Finset.card_le_card (ball_mono (le.trans u.within))))).trans (u.coarse h)

theorem chart_volume (h : Low x) : x.growth (reach t*Y t^50) ≤ Y t :=
  (u.volume_limit h ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (u.Lp.trans u.LY) (by decide)) u.reach_pos.le).trans u.cap)).trans u.LY

theorem short_depth (h : Low x) (J : Subgroup x.f.Q) [Group.IsSolvable J]
    (ctl : Layers.Controlled (wordBalls x.A) (3*reach t) J) :
    Layers.term J (depth t) = ⊥ := by
  have lo : 10^30 ≤ L t := Nat.cast_le (α:=ℝ) |>.mp (by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    linarith only [u.lob])
  apply Depth.Initial.vanish x.f (wordBalls x.A) J _
    (mul_pos (by norm_num) u.reach_pos) ctl lo u.depth_size
  apply u.volume_limit h
  rw [mul_comm 3, mul_assoc]
  apply le_trans _ u.cap
  refine mul_le_mul_of_nonneg_left ?_ u.reach_pos.le
  refine (mul_le_mul_of_nonneg_right (by linarith only [u.lob] : 3 ≤ (L t:ℝ))
    (pow_nonneg (lp _).le _)).trans ?_
  unfold Y
  rw [← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ u.Lp (by decide)

end Span
end Low
end BabaiDiameter.LogLog
