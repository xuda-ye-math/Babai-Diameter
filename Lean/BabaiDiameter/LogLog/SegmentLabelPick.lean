import BabaiDiameter.LogLog.SegmentLabelScale

/-! A retained element simultaneously controls a centralizer and the
probability that the difference has its order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Screen
open scoped Classical

namespace Label

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable {u t : ℝ}

theorem within (s : Scales) (one : 1 ≤ u)
    (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ)) (le : t ≤ s.W^300) :
    t*u ≤ (s.R:ℝ)^(0.04:ℝ) :=
  ((mul_le_mul_of_nonneg_right le (zero_le_one.trans one)).trans room).trans
    (rpow_le_rpow_of_exponent_le s.R1 (by norm_num))

theorem cover (st : x.Stalled cut s.count) (one : 1 ≤ u)
    (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ)) :
    (x.balls.dilate (zero_le_one.trans one)).sets (s.W^22) ⊆
      x.f.V.sets ((s.P:ℝ)^100000) := by
  have le := within s one room (pow_le_pow_right₀ s.W1 (by decide : 22 ≤ 300))
  have reach := (le.trans (rpow_le_self_of_one_le s.R1 (by norm_num))).trans
    (le_self_pow₀ s.R1 (by decide : (1200:ℕ) ≠ 0))
  exact (x.balls.mono reach).trans ((Active.short_six st).trans
    (x.f.V.mono (pow_le_pow_right₀ s.P1 (by decide))))

theorem growth (one : 1 ≤ u)
    (top : x.fLog (s.W^300*u) ≤ x.fLog u+x.base/1000)
    (tp : 0 ≤ t) (le : t ≤ s.W^300) :
    log ((((x.balls.dilate (zero_le_one.trans one)).sets t).card:ℝ)) ≤ x.fLog u+x.fLog u/1000 := by
  have up := zero_le_one.trans one
  have b : x.base ≤ x.fLog u := volume_mono x.balls zero_le_one one
  have grow := volume_mono x.balls (mul_nonneg tp up) (mul_le_mul_of_nonneg_right le up)
  exact grow.trans (top.trans (by linarith only [b]))

theorem base_volume (x : Stage s) (one : 1 ≤ u) :
    log (((x.balls.dilate (zero_le_one.trans one)).sets 1).card:ℝ) = x.fLog u := by
  change x.fLog (1*u) = x.fLog u
  rw [one_mul]

theorem pick (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (big : s.bStar ≤ x.base) (one : 1 ≤ u)
    (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ))
    (top : x.fLog (s.W^300*u) ≤ x.fLog u+x.base/1000) :
    ∃ z ∈ x.balls.sets (2*u), z ≠ 1 ∧
      x.fLog u/(r.d.K*height s) < center x.balls (s.W^9*u) z ∧
      exp (-(3*center x.balls (s.W^9*u) z)) ≤
        orderMass (x.balls.dilate (zero_le_one.trans one)) (orderOf z) := by
  let V := x.balls.dilate (zero_le_one.trans one)
  have b : x.base ≤ x.fLog u := volume_mono x.balls zero_le_one one
  have h := (setup w r).trans ((entropy w big).trans b)
  have p := pow_nonneg s.Wp.le 22
  obtain ⟨q⟩ := r.d.choose (V := V) ((short r).trans (lower s)) h
    (base_volume x one) (outer w) (growth one top p (pow_le_pow_right₀ s.W1 (by decide)))
  obtain ⟨a⟩ := w.amplified x.f
  have sub := cover st one room
  have model := a.model.restrict sub (V.one p) (fun _ hx => V.inv hx) le_rfl
  have two : 2 ≤ s.W^22 := (by linarith only [s.W_large] : 2 ≤ s.W).trans
    (le_self_pow₀ s.W1 (by decide))
  have gap := a.gap.mono ((V.mono two).trans sub)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 10^244))
  have err : 1/(s.P:ℝ)^10000 ≤ 3 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ s.P1)).trans (by norm_num)
  exact q.retained (Screen.Model.of_local model (precision w) err) gap (dim a) (window w)

end Label
end BabaiDiameter.LogLog.Bridge
