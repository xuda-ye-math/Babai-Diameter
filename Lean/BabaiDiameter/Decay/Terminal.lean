import BabaiDiameter.Decay.Induction

/-! Choosing depth twice the terminal level makes the probability cost uniform in dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def level (n : ℕ) := n+10

def depth (n : ℕ) := 2 * level n

theorem numeric (n : ℕ) : (n:ℝ) * 4^(depth n) * (1/64:ℝ)^(level n) ≤ 1/10^6 := by
  have le : (n:ℝ) ≤ (4:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4)]
  rw [depth,pow_mul,mul_assoc,← mul_pow,show (4:ℝ)^2 * (1/64) = 4⁻¹ by norm_num,
    level,pow_add,inv_pow]
  calc
    _ ≤ (4:ℝ)^n * (((4:ℝ)^n)⁻¹ * (4⁻¹:ℝ)^10) := by gcongr
    _ ≤ _ := by rw [← mul_assoc,mul_inv_cancel₀ (by positivity)]; norm_num

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  {C : FieldAt b (Submodule K V)} {f : Recipe b H}

theorem terminal (lim : ∀ v, Limited ρ μ (C v) (f v)) {j : ℕ}
    (d : b = depth (finrank K V)) (k : j = level (finrank K V)) (e : Edge b) :
    meanDim ρ μ C f b j (source e) e.2 ≤ 1/10^6 :=
  (dim_bound lim (le_refl b) j (source e) e.2).trans (by rw [d,k]; exact numeric _)


end BabaiDiameter.Decay
