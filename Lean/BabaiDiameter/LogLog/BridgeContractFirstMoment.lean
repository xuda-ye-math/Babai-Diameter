import BabaiDiameter.LogLog.BridgeContractTransport

/-! Second-moment control for the inverse-image error in the first segment. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {G ι : Type} [Group G] [Fintype ι] {d : ℕ}
  {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {N : Scale} {f r : ℝ}

theorem inverse_error (μ : Law ι) (b : ι → E d)
    (moment : ∀ T : E d →L[ℝ] E d, μ.ex (fun i => ‖T (b i)‖^2) ≤ N.tau f/2*hs2 T)
    (large : N.J ≤ f) (rp : 0 < r) (C : E d →L[ℝ] E d) (w A : E d)
    (g : G) (c : ι → G)
    (ready : √(hs2 ((U g).toContinuousLinearMap.comp C-C)) ≤ N.penalty f)
    (err : μ.ex (fun i => ‖δ U w (c i)-A-r • C (b i)‖^2) ≤ (r/N.R^94)^2) :
    μ.ex (fun i => ‖δ U w ((c i)⁻¹*g*c i) - U (c i)⁻¹ (δ U (w+A) g)‖^2) ≤
      (r/N.R^10)^2 := by
  let T := (U g).toContinuousLinearMap.comp C-C
  let e := fun i => δ U w (c i)-A-r • C (b i)
  have v : √(μ.ex (fun i => ‖T (b i)‖^2)) ≤ 1/N.R^78 := by
    have a := mul_le_mul_of_nonneg_left (sqrt_le_iff.mp ready).2
      (half_pos (N.tau_pos large)).le
    exact sqrt_le_iff.mpr ⟨div_nonneg zero_le_one (pow_nonneg N.Rp.le _),
      (moment T).trans (a.trans (N.noise_sq large))⟩
  have k : √(μ.ex (fun i => ‖e i‖^2)) ≤ r/N.R^94 :=
    sqrt_le_iff.mpr ⟨div_nonneg rp.le (pow_nonneg N.Rp.le _),err⟩
  have s := Path.law_lipschitz μ (fun i => r • T (b i)) (fun i => T (b i)) rp.le
    (fun _ => by rw [norm_smul,Real.norm_of_nonneg rp.le])
  have t := Path.law_lipschitz μ (fun i => δ U (e i) g) e (by norm_num : (0:ℝ) ≤ 2)
    (fun i => delta_norm U _ _)
  have l := Path.law_triangle μ _ _ _ (fun i => decompose U w A g (c i) C (b i) r)
  have a := s.trans (mul_le_mul_of_nonneg_left v rp.le)
  have h := t.trans (mul_le_mul_of_nonneg_left k (by norm_num))
  exact (sqrt_le_iff.mp (l.trans ((add_le_add a h).trans (N.noise_total rp)))).2

end Contract

end BabaiDiameter.LogLog.Bridge
