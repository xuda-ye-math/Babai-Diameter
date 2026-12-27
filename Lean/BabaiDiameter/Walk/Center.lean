import BabaiDiameter.Walk.Accuracy

/-! Translating a center by an inverse regular action absorbs a common left
convolution in both terms of the pair. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X R : ℝ} {v z : G → ℝ} {j : ℕ}

noncomputable def stepEnergy (μ : Law G) (w : G → ℝ) :=
  μ.ex fun g => displacement w g ^ 2

theorem stepEnergy_nonneg (μ : Law G) (w : G → ℝ) : 0 ≤ stepEnergy μ w :=
  μ.ex_nonneg _ fun _ => sq_nonneg _

theorem stepEnergy_orbit (μ : Law G) (x : G) (v z : G → ℝ) :
    stepEnergy (signedOrbit μ x) (v+z) = μ.ex (quadratic v x z) :=
  signedOrbit_even μ x (fun g => displacement (v+z) g ^ 2)
    (fun g => congrArg (· ^ 2) (displacement_inv _ g))

theorem stepEnergy_cap {μ ν : Law G} {b : ℝ} (hb : 0 ≤ b)
    (hd : Dominated μ ν (exp b)) (x : G) (v z : G → ℝ) :
    stepEnergy (signedOrbit μ x) (v+z) ≤ energy v ν x b z := by
  rw [stepEnergy_orbit]
  exact le_cappedMax hb hd _

noncomputable def shiftCenter (v z : G → ℝ) (d : G) : G → ℝ :=
  (v+z) ∘ Equiv.mulLeft d - v

theorem shiftCenter_norm (v z : G → ℝ) (d : G) :
    l2Norm (shiftCenter v z d) ≤ l2Norm z + displacement v d := by
  rw [← displacement_inv v d]
  have eq : shiftCenter v z d = z ∘ Equiv.mulLeft d +
      (fun x => v ((d⁻¹)⁻¹*x) - v x) := by
    funext x
    simp [shiftCenter]
    ring
  rw [eq]
  exact (l2Norm_add_le _ _).trans_eq (by rw [l2Norm_comp_equiv]; rfl)

theorem quadratic_shift (v z : G → ℝ) (x d g : G) :
    quadratic v x z (d*g) = quadratic v x (shiftCenter v z d) g := by
  have eq : v + shiftCenter v z d = (v+z) ∘ Equiv.mulLeft d := add_sub_cancel _ _
  unfold quadratic displacement
  rw [eq,← l2Norm_comp_equiv (fun y => (v+z) (((d*g)*x*(d*g)⁻¹)⁻¹ * y) - (v+z) y)
    (Equiv.mulLeft d)]
  simp [Function.comp_def,mul_assoc]

noncomputable def middleRadius (X : ℝ) (j : ℕ) := gridCenter X j - 1/(2*X^6)

theorem middleRadius_gap (X : ℝ) (j : ℕ) :
    middleRadius X j = gridCenter X (j+1) + 1/(2*X^6) := by
  rw [middleRadius,gridCenter_succ]
  ring

theorem Regime.middle_bounds (reg : Regime k X) (hj : j ≤ gridSize X) :
    0 ≤ gridCenter X (j+1) ∧ gridCenter X (j+1) ≤ middleRadius X j ∧ middleRadius X j ≤ 1/4 := by
  have xp := reg.positive
  exact ⟨(reg.usable_grid (Nat.succ_le_succ hj)).2.2.1,
    by rw [middleRadius_gap]; exact le_add_of_nonneg_right (by positivity),
    (sub_le_self _ (by positivity : 0 ≤ 1/(2*X^6))).trans
      (reg.usable_grid (hj.trans (Nat.le_succ _))).2.2.2⟩

namespace FailedWindow
variable [DecidableEq G] {S A : Finset G} {r : ℕ} (h : FailedWindow k X S v R A r)
include h

theorem scale_margin : R * radiusScale k X ^ 1000 ≤ l2Norm v := by
  have le := h.upper
  rw [exp_neg,← div_eq_mul_inv] at le
  have le' := ((le_div_iff₀ (exp_pos _)).mp le).trans h.critical.radius_le_norm
  rwa [radiusScale,← exp_nat_mul,Nat.cast_ofNat]

theorem path_margin : pathBudget k X * R ≤ 1/(2*X^6) * l2Norm v := by
  have reg := h.critical.regime
  have xp := reg.positive
  have rp := zero_lt_one.trans_le h.lower
  have q := h.critical.radius_exceeds
  have le : 2*X^18 ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (m:=19) (by norm_num))
    rw [pow_succ,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),pathBudget,walkScale_eq]
  apply le_trans _ h.scale_margin
  rw [show radiusScale k X ^ 200 * X^12 * R * (2*X^6) =
      R * (radiusScale k X ^ 200 * (2*X^18)) by ring]
  apply mul_le_mul_of_nonneg_left _ rp.le
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ q.le (by decide))

theorem shifted_mem (hz : z ∈ centers v (middleRadius X j)) {d : G}
    (hd : d ∈ ball A (pathBudget k X)) : shiftCenter v z d ∈ centers v (gridCenter X j) := by
  have le := mem_dispBall.mp (word_subset_disp (zero_le_one.trans h.lower)
    h.critical.regime.pathBudget_pos.le h.aux.sub hd)
  change l2Norm z ≤ _ at hz
  unfold middleRadius at hz
  exact (shiftCenter_norm v z d).trans (by linarith only [hz,le,h.path_margin])

end FailedWindow
end BabaiDiameter
