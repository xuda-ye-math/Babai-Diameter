import BabaiDiameter.LogLog.LowEmbed

/-! A second application of the local detector supplies the coefficients
on the full order-test ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}
variable {w : World s} {r : Rates s} {M : ℝ}
open Screen Powers
variable {a b c g : ℝ} {k : ℕ}

namespace Success
variable (z : Success x) (p : Ticket r x.b g (weight x) k)

include p

theorem rescaled (cp : 0 < c) (room : (k:ℝ)^310*c ≤ b) :
    (Ticket.width k)^6*((k:ℝ)^300*(4*c)) ≤ b := by
  rw [←mul_assoc,←mul_assoc]
  apply le_trans _ room
  apply mul_le_mul_of_nonneg_right _ cp.le
  have a := pow_le_pow_left₀ p.wpos.le p.wk 6
  apply (mul_le_mul (mul_le_mul_of_nonneg_right a (pow_nonneg p.pos.le _))
    (by linarith only [p.big] : 4 ≤ (k:ℝ)) (by norm_num)
      (mul_nonneg (pow_nonneg p.pos.le _) (pow_nonneg p.pos.le _))).trans
  rw [←pow_add,←pow_succ]
  exact pow_le_pow_right₀ p.one (by decide)

set_option maxRecDepth 8192 in
theorem supply (h : Low x) (w : World s) (z : Success x)
    (one : 1 ≤ c) (room : (k:ℝ)^310*c ≤ b) (fit : b ≤ L s.J)
    (top : x.growth b ≤ x.growth c+x.b/√(weight x))
    (thin : Thin (wordBalls x.A) b (x.b/(k:ℝ)^20)) :
    Orders.Available ((wordBalls x.A).dilate (by linarith only [one] : 0 ≤ 4*c)) k x.b := by
  have cp := zero_lt_one.trans_le one
  let V := (wordBalls x.A).dilate (by positivity : 0 ≤ 4*c)
  let a := (k:ℝ)^300*(4*c)
  let v := Ticket.width k
  have first : c ≤ a := (by linarith only [cp] : c ≤ 4*c).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ p.one))

  have ap := cp.trans_le first
  have hi : v^6*a ≤ b := rescaled p cp room
  have v2 : 2 ≤ v := by linarith only [p.kwide,r.d.large]
  have high : 2 ≤ v^6 := v2.trans (le_self_pow₀ (one_le_two.trans v2) (by decide))
  have small : a ≤ b := (le_mul_of_one_le_left ap.le (one_le_two.trans high)).trans hi
  let B := (wordBalls x.A).dilate ap.le
  have eq : log ((B.sets 1).card:ℝ) = x.growth a := by
    change x.growth (1*a) = _
    rw [one_mul]
  have lo := basic x (one.trans first)
  have last : log ((B.sets (v^6)).card:ℝ) ≤ x.growth a+x.growth a/1000 :=
    (volume_mono (wordBalls x.A) (mul_nonneg (pow_nonneg p.wpos.le _) ap.le) hi).trans
      (top.trans (add_le_add (volume_mono (wordBalls x.A) cp.le first)
        (p.spread.trans (p.top lo))))
  obtain ⟨q⟩ := r.d.choose p.kwide (p.large ((many p h w).trans lo)) eq le_rfl last
  have := z.l.chart.model.dimension
  obtain ⟨m,gap⟩ := z.apply_at h (narrow w) ap high (hi.trans fit) (z.l.dim⁻¹*r.d.factorBound)
    p.wpos (p.wk.trans p.kv)
  have sm : Thin B (v^6) (x.growth a/(r.d.K*v)) :=
    thin.mono (mul_nonneg (pow_nonneg p.wpos.le _) ap.le) hi (p.thin lo p.wpos p.wk)

  obtain ⟨ρ,st,bd,cf⟩ := q.flat m gap sm
  have sub : V.sets ((k:ℝ)^300) ⊆ B.sets 2 :=
    ball_mono (show a ≤ 2*a by linarith only [ap])
  exact z.available p h (narrow w) V (ball_mono (small.trans fit)) ρ st bd
    ((maxCoeff_mono sub).trans cf)

end Success
end Low
end BabaiDiameter.LogLog
