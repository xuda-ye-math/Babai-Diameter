import BabaiDiameter.LogLog.BridgeOptimal

/-! A scale, penalty and translation with small Gaussian squared distance.
The scale price is chosen strictly above the initial cost divided by the
available interval length. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

namespace Region
variable (s : Region d)

theorem slope_eq {t : ℝ} {u : E d}
    (station : (s.stretch t).mean 1 u - u = penalty t • u) :
    s.slope t u = d - (s.stretch t).spread 1 u - (penalty t ^ 2 + penalty t) * ‖u‖^2 := by
  have m : (s.stretch t).mean 1 u = (penalty t + 1) • u := by
    rw [add_smul,one_smul]
    exact sub_eq_iff_eq_add.mp station
  unfold slope
  rw [(s.stretch t).centered zero_lt_one 0 u,sub_zero,m,norm_smul,Real.norm_of_nonneg
    (add_nonneg (penalty_pos t).le zero_le_one),real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem risk_optimal (origin : (0:E d) ∈ s.carrier) {k t L : ℝ} {u : E d}
    (ht : 0 ≤ t) (tl : t < L)
    (low : ∀ v ∈ Icc (0:ℝ) L, ∀ z : E d, s.objective k (t,u) ≤ s.objective k (v,z)) :
    (s.stretch t).risk 1 u + penalty t * ‖u‖^2 ≤ 800*k := by
  have station := s.stationary ht (low t ⟨ht,tl.le⟩)
  have budget := s.derivative_bound ht tl (fun v h => low v h u)
  have b := (s.stretch t).risk_le 1 zero_lt_one u u
  rw [score,station,norm_smul,Real.norm_of_nonneg (penalty_pos t).le] at b
  have e : penalty t ^ 2 ≤ penalty t := sq_le (penalty_pos t).le (penalty_le_one ht)
  linarith only [s.slope_nonneg origin t u,s.slope_eq station,b,budget,
    mul_le_mul_of_nonneg_right e (sq_nonneg ‖u‖)]

theorem risk_shift (t : ℝ) (u : E d) :
    (s.stretch t).risk 1 u =
      ∫ z, Metric.infDist (z+u) (dilate s.carrier t)^2 ∂stdGaussian (E d) := by
  unfold risk
  rw [free_integral (f:=fun y => Metric.infDist y (s.stretch t).carrier ^ 2)
    ((Metric.continuous_infDist_pt _).pow 2).measurable]
  simp only [one_smul,add_comm u,stretch]

end Region

theorem parameters {B : Set (E d)} (cl : IsClosed B) (cv : Convex ℝ B)
    (inside : (0:E d) ∈ interior B) {J L : ℝ} (jp : 0 < J) (lp : 0 < L)
    (prob : exp (-2*J) ≤ (stdGaussian (E d)).real B) :
    ∃ (t ε : ℝ) (u : E d), 0 ≤ t ∧ t ≤ L ∧ exp (-L/100) ≤ ε ∧ ε ≤ 1 ∧
      (∫ z, Metric.infDist (z+u) (dilate B t)^2 ∂stdGaussian (E d)) +
        ε*‖u‖^2 ≤ 2000*J/L := by
  let s : Region d := ⟨B,cl,cv,⟨0,inside⟩⟩
  let k := (5/2)*J/L
  have price : 2*J < k*L := by
    unfold k
    rw [div_mul_cancel₀ _ lp.ne']
    linarith only [jp]
  obtain ⟨t,u,ht,tl,low⟩ := s.minimizer jp lp price prob
  refine ⟨t,penalty t,u,ht,tl.le,penalty_anti tl.le,penalty_le_one ht,?_⟩
  have b := s.risk_optimal (interior_subset inside) ht tl low
  rw [s.risk_shift] at b
  exact b.trans_eq (by unfold k; ring)

end BabaiDiameter.LogLog.Bridge
