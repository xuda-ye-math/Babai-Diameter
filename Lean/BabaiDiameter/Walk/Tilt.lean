import BabaiDiameter.Walk.Resolvent

/-! The potential of a change of endpoint law. Occupations and traversals
are finite measures on the group and its directed edges. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset
variable {G : Type*} [Group G] [Fintype G] {a B : ℝ} {σ τ : Law G}

structure Tilt (σ τ : Law G) (a B : ℝ) : Prop where
  scale : 1 < a
  cap : Dominated τ (geometric σ scale) (exp B)

namespace Tilt
variable (T : Tilt σ τ a B)

noncomputable def base := geometric σ T.scale
noncomputable def density (x : G) := τ.mass x / T.base.mass x
noncomputable def potential (x : G) := T.base.ex fun d => T.density (d*x)

include T in
theorem positive : 0 < a := by linarith [T.scale]

theorem density_nonneg (x : G) : 0 ≤ T.density x :=
  div_nonneg (τ.mass_nonneg _) (T.base.mass_nonneg _)

theorem density_cancel (x : G) : T.base.mass x * T.density x = τ.mass x := by
  by_cases zero : T.base.mass x = 0
  · have le : τ.mass x ≤ exp B * T.base.mass x := T.cap x
    rw [zero,mul_zero] at le
    rw [zero,zero_mul]
    exact le.antisymm (τ.mass_nonneg _ ) |>.symm
  exact mul_div_cancel₀ _ zero

theorem density_le (x : G) : T.density x ≤ exp B := by
  unfold density
  rcases (T.base.mass_nonneg x).eq_or_lt with eq|pos
  · rw [← eq,div_zero]
    exact (exp_pos _).le
  exact (div_le_iff₀ pos).mpr (T.cap x)

theorem potential_nonneg (x : G) : 0 ≤ T.potential x :=
  T.base.ex_nonneg _ fun _ => T.density_nonneg _

theorem potential_le (x : G) : T.potential x ≤ exp B :=
  T.base.ex_le_const fun _ => T.density_le _

theorem potential_one : T.potential 1 = 1 := by
  simp only [potential,mul_one,Law.ex_eq_sum_mass,density_cancel,Law.sum_mass]

theorem potential_eq (x : G) :
    T.potential x = (1/a)*T.density x + survival a * σ.ex (fun s => T.potential (s*x)) := by
  unfold potential base
  rw [geometric_renewal_right,one_mul,ex_convolve_right]
  simp only [mul_assoc]

end Tilt
end BabaiDiameter
