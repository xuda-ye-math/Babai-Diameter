import BabaiDiameter.Mixing.Action

/-! An integer-scaled penalty for a large average intersection. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
variable (ρ : H →* (V ≃ₗ[K] V)) (U : Submodule K V) (μ : Law H) (i : ℕ)
  (W : Submodule K V)

noncomputable def score : ℝ :=
  (finrank K V:ℝ)^3 * μ.ex (fun g => dim (act ρ g U ⊓ W)) -
    (finrank K V:ℝ)^2 * dim U * dim W - i * dim W

theorem score_step (ν : Law H) :
    score ρ U (convolve ν μ) i W = ν.ex fun t => score ρ U μ i (act ρ t⁻¹ W) := by
  simp only [score,dim_act,ex_convolve,act_mul,exchange ρ _ (act ρ _ U) W,
    Law.ex_sub, Law.ex_const,Law.ex_const_mul]

@[simp] theorem score_bot : score ρ U μ i ⊥ = 0 := by simp [score]

theorem score_top : score ρ U μ i ⊤ ≤ 0 := by
  simp only [score,inf_top_eq,dim_act,μ.ex_const,dim_top]
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) (finrank K V))
  linarith only [h]

variable [FiniteDimensional K V]

theorem score_upper : score ρ U μ i W ≤ (finrank K V:ℝ)^4 := by
  have h := μ.ex_le_const (fun g => dim_le (act ρ g U ⊓ W))
  have b := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (finrank K V:ℝ)^3)
  have a := dim_nn U
  have c := dim_nn W
  exact (sub_le_self _ (by positivity)).trans ((sub_le_self _ (by positivity)).trans
    (b.trans_eq (by ring)))

theorem score_super (T : Submodule K V) :
    score ρ U μ i W + score ρ U μ i T ≤ score ρ U μ i (W ⊔ T) + score ρ U μ i (W ⊓ T) := by
  have h := μ.ex_mono fun g => supermodular W T (act ρ g U)
  rw [μ.ex_add,μ.ex_add] at h
  have b := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (finrank K V:ℝ)^3)
  unfold score
  linarith only [b,congrArg (fun x : ℝ => ((finrank K V:ℝ)^2*dim U+i)*x) (modular W T)]


end BabaiDiameter.Mixing
