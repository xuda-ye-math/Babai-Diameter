import BabaiDiameter.LogLog.PowerLabels

/-! Filtering by a centralizer is monotone in the radius. A bound
on its logarithmic size supplies enough independent conjugating words. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

open Screen
variable {G : Type} [Group G] {V : BallSystem G} {a b H L L' : ℝ}

theorem volume_mono (V : BallSystem G) (ha : 0 ≤ a) (ab : a ≤ b) :
    log ((V.sets a).card:ℝ) ≤ log ((V.sets b).card:ℝ) :=
  log_le_log (Nat.cast_pos.mpr (V.positive ha)) (Nat.cast_le.mpr (Finset.card_le_card (V.mono ab)))

theorem center_pos (V : BallSystem G) (ha : 0 ≤ a) (x : G) :
    0 < (((V.sets a).filter (fun g => Commute g x)).card:ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨V.one ha,Commute.one_left _⟩⟩)

theorem center_mono (V : BallSystem G) (ha : 0 ≤ a) (ab : a ≤ b) (x : G) :
    center V a x ≤ center V b x :=
  log_le_log (center_pos V ha x) (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter _ (V.mono ab))))

theorem Screen.Thin.mono (h : Thin V b L) (ha : 0 ≤ a) (ab : a ≤ b) (le : L ≤ L') :
    Thin V a L' := fun x hx nx => (center_mono V ha ab x).trans ((h x (V.mono ab hx) nx).trans le)

namespace Powers
variable {r : Rates s} {k : ℕ}

theorem Size.pool (h : Size r k) (large : r.d.K*(height k)^2 ≤ H)
    (lo : H ≤ log ((V.sets (1/10)).card:ℝ))
    (thin : Thin V 2 (H/(r.d.K*height k))) (z : G) (hz : z ∈ V.sets 2) (nz : z ≠ 1) :
    (k:ℝ)^3 * (((V.sets 2).filter (fun t => Commute t z)).card:ℝ) < (V.sets (1/10)).card := by

  have cp := center_pos V (by norm_num : (0:ℝ) ≤ 2) z
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.low)
  have ip := Nat.cast_pos (α:=ℝ) |>.mpr (V.positive (by norm_num : (0:ℝ) ≤ 1/10))
  rw [← log_lt_log_iff (mul_pos (pow_pos kp _) cp) ip,log_mul (by positivity) cp.ne',log_pow]
  have w : 1 ≤ height k := by linarith only [h.wp]
  have p : 2 ≤ r.d.K*height k :=
    (by linarith only [r.d.large] : 2 ≤ r.d.K).trans
      (le_mul_of_one_le_right (by linarith only [r.d.large]) w)
  have base : height k ≤ H := by
    refine le_trans (b := r.d.K*(height k)^2) ?_ large
    rw [pow_two,← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans w) (one_le_two.trans p)
  have bd := (thin z hz nz).trans
    (div_le_div_of_nonneg_left ((zero_le_one.trans w).trans base) (by norm_num) p)
  change ((3:ℕ):ℝ)*log k+center V 2 z < _
  push_cast
  unfold height at base w
  linarith only [base,w,bd,lo]

end Powers
end BabaiDiameter.LogLog
