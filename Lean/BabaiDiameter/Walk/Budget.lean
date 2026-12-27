import BabaiDiameter.Energy.Success
import BabaiDiameter.Walk.Occupation

/-! The lifetime, density and entropy budgets used at a selected index. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

noncomputable def pathCap (X : ℝ) (j : ℕ) := gridCap X j + X^2 + log 2
noncomputable def pathBudget (k X : ℝ) := walkScale k X * X^12

namespace Regime
variable {k X : ℝ} (reg : Regime k X) {j : ℕ}
include reg

theorem walkScale_pos : 0 < walkScale k X := zero_lt_one.trans reg.walkScale_large
theorem pathBudget_pos : 0 < pathBudget k X := mul_pos reg.walkScale_pos (pow_pos reg.positive _)

theorem pathBudget_min : 2*walkScale k X ≤ pathBudget k X := by
  rw [mul_comm]
  have high := le_self_pow₀ reg.xpos (by decide : 12 ≠ 0)
  exact mul_le_mul_of_nonneg_left (by linarith [reg.large] : 2 ≤ X^12) reg.walkScale_pos.le

theorem pathCap_lower (j : ℕ) : 0 ≤ pathCap X j := by
  have xp := reg.positive
  unfold pathCap gridCap
  have p : 0 ≤ log 2 := log_nonneg (by norm_num)
  positivity

theorem pathCap_upper (hj : j ≤ gridSize X + 1) :
    2 * pathCap X j + X + 4 ≤ X^9 := by
  have le := (reg.grid_cap_bounds hj).2
  have xp := reg.positive
  have p : X^8 ≤ X^9 / 10 := by
    linarith only [mul_le_mul_of_nonneg_right (by linarith [reg.large] : 10 ≤ X)
      (by positivity : 0 ≤ X^8)]
  unfold pathCap
  linarith only [le,p,reg.large,log_two_lt_d9,pow_le_pow_right₀ reg.xpos (by decide : 2 ≤ 8),
    le_self_pow₀ reg.xpos (by decide : 8 ≠ 0)]

theorem lifetime_budget (hj : j ≤ gridSize X + 1) :
    2*walkScale k X * (pathCap X j + 2) ≤ pathBudget k X := by
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [reg.pathCap_upper hj,reg.positive,
      pow_le_pow_right₀ reg.xpos (by decide : 9 ≤ 12)]) reg.walkScale_pos.le

theorem pathCap_room (j : ℕ) : 2 * exp (pathCap X j) * 2 ≤ exp (gridCap X (j+1)) := by
  have xu : 10 ≤ X := by linarith [reg.large]
  have u := mul_le_mul_of_nonneg_right xu (sq_nonneg X)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by norm_num),
    log_mul (by norm_num) (exp_pos _).ne',log_exp,gridCap_succ,pathCap]
  linarith only [u,log_two_lt_d9,one_le_pow₀ reg.xpos (n:=2)]

end Regime

namespace FailedWindow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r j : ℕ}
  (h : FailedWindow k X S v R A r)

include h in
theorem alphabet_nonempty : A.Nonempty := ⟨1,h.aux.admissible.unit⟩
noncomputable def letters : Law G := unifOn A h.alphabet_nonempty
noncomputable def smoothLaw : Law G := geometric h.letters h.critical.regime.walkScale_large

theorem symmetry : SymmetricLaw h.letters := by
  intro s
  have inv : s⁻¹ ∈ A ↔ s ∈ A :=
    ⟨fun e => by simpa using h.aux.admissible.inv _ e,h.aux.admissible.inv s⟩
  unfold letters
  simp only [mass_unifOn,inv]

theorem smooth_dominated {μ : Law G} {c : ℝ} (hd : Dominated μ h.reference c) (hc : 0 ≤ c) :
    Dominated (convolve h.smoothLaw μ) h.reference (c * 2) :=
  (hd.convolve_left h.smoothLaw).trans hc (geometric_double h.letters h.critical.regime.walkScale_large)

theorem tilt_of_dominated {τ : Law G} (hd : Dominated τ h.reference (exp (gridCap X j)*2)) :
    Tilt h.letters τ (2*walkScale k X) (pathCap X j) := by
  refine ⟨h.critical.regime.twice_walkScale, hd.mono ?_⟩
  rw [pathCap,exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right (sq_nonneg X)))
    (by norm_num)

theorem tilt_translate {τ : Law G} (hd : Dominated τ h.reference (exp (gridCap X j)*2))
    {x : G} (hx : x ∈ Vtlean.NonVN.ball A (⌈2*X⌉₊:ℝ)) :
    Tilt h.letters (τ.map (fun g => g*x)) (2*walkScale k X) (pathCap X j) := by
  have tr := (reference_translation h.critical.regime h.aux.admissible h.aux.small hx).1
  refine ⟨h.critical.regime.twice_walkScale,
    ((hd.map (fun g => g*x)).trans (by positivity) tr).mono ?_⟩
  rw [pathCap,exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by ring)

end FailedWindow
end BabaiDiameter
