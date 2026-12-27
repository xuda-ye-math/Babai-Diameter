import BabaiDiameter.Decay.Recurrence

/-! A weighted dimension bound at every depth and level. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  {C : FieldAt b (Submodule K V)} {f : Recipe b H}

theorem dim_bound (lim : ∀ v, Limited ρ μ (C v) (f v)) {l : ℕ} (le : l ≤ b)
    (j : ℕ) (v : Vertex b) (i : Port) :
    meanDim ρ μ C f l j v i ≤ (finrank K V:ℝ) * 4^l * (1/64:ℝ)^j := by
  induction l generalizing j v i with
  | zero =>
    cases j with
    | zero => simp [meanDim]
    | succ j =>
      simp only [meanDim,flag,Nat.succ_ne_zero,ite_false,dim_bot,Law.ex_const]
      positivity
  | succ l ih =>
    cases j with
    | zero =>
      simp only [meanDim,flag_zero,dim_top,Law.ex_const,pow_zero,mul_one]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    | succ j =>
      have h : l ≤ b := by omega
      apply (recurrence lim le v i j).trans
      have a := ih h (j+1) (cross v (left i)) (left i)
      have d := ih h (j+1) (cross v (right i)) (right i)
      rw [pow_succ _ j] at a d
      rw [pow_succ _ l,pow_succ _ j]
      linarith only [a,d,ih h j (cross v (left i)) (left i),ih h j (cross v (right i)) (right i)]


end BabaiDiameter.Decay
