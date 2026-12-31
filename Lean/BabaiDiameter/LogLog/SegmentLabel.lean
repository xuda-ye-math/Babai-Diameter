import BabaiDiameter.LogLog.SegmentLabelCommon

/-! One nontrivial difference supplies the power count and the centralizer. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Screen
open scoped Classical

set_option maxRecDepth 4096 in
theorem label {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (big : s.bStar ≤ x.base)
    (thin : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ)))
    {u : ℝ} (one : 1 ≤ u) (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ))
    (top : x.fLog (s.W^300*u) ≤ x.fLog u+x.base/1000)
    (yes : Orders.Available (x.balls.dilate (zero_le_one.trans one)) s.W (x.fLog u)) :
    ∃ z ∈ x.balls.sets (2*u), z ≠ 1 ∧ ∃ k : ℕ, k ≤ orderOf z ∧ (k:ℝ) ≤ s.W ∧
      s.ℓ ≤ k ∧ x.base/(10^260*r.A*k) ≤ center x.balls (s.W^9*u) z := by
  obtain ⟨z,hz,nz,lo,p⟩ := Label.pick w r st big one room top
  have hi := Label.upper_center thin one room z hz nz
  have bp := Active.baseP st
  have b : x.base ≤ x.fLog u := volume_mono x.balls zero_le_one one
  refine ⟨z,hz,nz,?_⟩
  by_cases h : (orderOf z:ℝ) ≤ s.W
  · have op := orderOf_pos z
    have two : 2 ≤ orderOf z := by
      have ne := mt orderOf_eq_one_iff.mp nz
      omega
    have up := Label.probability w st big thin one room top yes two h
    have kp : 0 < (orderOf z:ℝ) := Nat.cast_pos.mpr op
    have cost := Label.short_pay r bp.le b kp (p.trans up)
    exact ⟨orderOf z,le_rfl,h,Label.enough r bp kp cost hi,cost⟩
  have small := Nat.floor_le s.Wp.le
  have below := Nat.cast_le.mp (small.trans (le_of_not_ge h))
  have near := Nat.lt_floor_add_one s.W
  have kp : 0 < (⌊s.W⌋₊:ℝ) := by linarith only [near,s.W_large]
  have cost := Label.long_pay r bp.le b
    (by linarith only [near,s.W_large] : s.W ≤ 2*(⌊s.W⌋₊:ℝ)) lo.le
  exact ⟨⌊s.W⌋₊,below,small,Label.enough r bp kp cost hi,cost⟩

end BabaiDiameter.LogLog.Bridge
