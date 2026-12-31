import BabaiDiameter.LogLog.BridgeDirectionObserve

/-! Random and ordinary Taylor estimates for a single bridge step. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem direction_step {d : ℕ} {G : Type} [Group G] [Fintype G] (s : Frame G d) {σ ε t : ℝ}
    (into : s.orbit.Cover) (adm : s.Admissible σ ε t) {r : ℝ} (rp : 0 < r)
    (hi : r ≤ s.N.R^(0.4:ℝ)) (a : E d) (near : ‖a-s.w‖ ≤ 100*s.N.R^(0.001:ℝ)*r)
    (A : E d →L[ℝ] E d) (op : ‖A‖ ≤ s.N.R^(0.001:ℝ))
    {ι : Type} [Fintype ι] (μ : Law ι) (b : ι → E d)
    (proxy : Proxy μ b (s.N.R^45/s.N.J)) (bounded : ∀ i, ‖b i‖ ≤ 100) :
    let F := s.B ε t 1
    μ.ex (fun i => ‖F (a+r • A (b i)) - F a - r • fderiv ℝ F s.w (A (b i))‖^2) ≤
      (r/s.N.R^200)^2 := by
  have h := Perturbation.random_bound (s.B_derivative adm 1) s.w a r μ
    (fun i => A (b i)) (K := 1 / s.N.power 400)
    (fun u hu => s.derivative_average into adm A op μ b proxy _
      (fun i => s.on_segment rp hi a near A op (b i) (bounded i) hu))
  exact h.trans_eq (by rw [div_pow,← pow_mul,s.N.power_eq,mul_one_div])

theorem ordinary {d : ℕ} {G : Type} [Group G] [Fintype G] (s : Frame G d) {σ ε t : ℝ}
    (_into : s.orbit.Cover) (adm : s.Admissible σ ε t) (h : E d) (_small : ‖h‖ ≤ s.N.R^4) :
    let F := s.B ε t 1
    ‖F (s.w+h) - F s.w - fderiv ℝ F s.w h‖ ≤ ‖h‖^2 * (√s.N.J / s.N.R^1149) := by
  exact Perturbation.ordinary_bound (s.B_derivative adm 1) s.w h
    (div_nonneg (sqrt_nonneg _) (pow_nonneg s.N.Rp.le _))
    (fun x => (norm_le_sqrt_hs2 _).trans (variation s adm x s.w))

end BabaiDiameter.LogLog.Bridge
