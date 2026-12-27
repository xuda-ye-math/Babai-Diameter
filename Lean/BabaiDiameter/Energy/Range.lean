import BabaiDiameter.Energy.Bounds

/-! All single and paired energies are confined to one positive interval. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X R b c t : ℝ} {A S : Finset G} {v : G → ℝ}

noncomputable def lowerEnergy (k X : ℝ) (S : Finset G) :=
  (budgetRadius k X S / (2*budgetCap k X))^2

noncomputable def upperEnergy (k X R : ℝ) :=
  (R * radiusScale k X^205)^2

noncomputable def logRange (k X : ℝ) := 10^42 * (k * log X) * log X

namespace Critical
variable [IsSimpleGroup G] (h : Critical k X S v)
include h

theorem lowerEnergy_pos : 0 < lowerEnergy k X S := by
  have dp := (by positivity : (0:ℝ) < exp (10^18 * (k * log X))/2).trans_le h.budget_floor
  have cp : 0 < budgetCap k X := exp_pos _
  unfold lowerEnergy
  positivity

theorem log_interval (rp : 1 ≤ R) (fit : R ≤ budgetRadius k X S * exp (-(1000*(k*log X)))) :
    log (upperEnergy k X R) - log (lowerEnergy k X S) ≤ logRange k X := by
  have reg := h.regime
  have up := reg.parameter_positive
  have d := (by positivity : (0:ℝ) < exp (10^18 * (k * log X))/2).trans_le h.budget_floor
  have cap : 0 < budgetCap k X := exp_pos _
  have q : 0 < radiusScale k X := exp_pos _
  have r0 := zero_lt_one.trans_le rp
  have le : R ≤ budgetRadius k X S := fit.trans
    (mul_le_of_le_one_right d.le (exp_le_one_iff.mpr (by linarith)))
  have step := log_le_log r0 le
  rw [upperEnergy,lowerEnergy,log_pow,log_pow,log_mul r0.ne' (by positivity),
    log_div d.ne' (by positivity), log_mul (by norm_num) cap.ne',log_pow,
    budgetCap,log_exp,radiusScale,log_exp,Nat.cast_ofNat,Nat.cast_ofNat,logRange]
  have big := mul_le_mul_of_nonneg_left reg.log_high up.le
  linarith only [step,big,h.scale_large,log_two_lt_d9]

theorem single_range (rp : 1 ≤ R) (aux : Auxiliary (displacementBalls v) S R X A)
    {x : G} (hx : x ≠ 1) (word : x ∈ ball A (radiusScale k X^2))
    (lo : X^2 ≤ b) (hi : b ≤ X^8) (cp : 0 ≤ c) (cs : c ≤ 1/4) :
    lowerEnergy k X S ≤ singleEnergy v (referenceLaw h.regime aux.admissible) x b c ∧
      singleEnergy v (referenceLaw h.regime aux.admissible) x b c ≤ upperEnergy k X R := by
  have bp := (sq_nonneg _).trans lo
  obtain ⟨⟨z,hz,eq⟩,min⟩ := single_energy_min v (referenceLaw h.regime aux.admissible) x bp cp
  constructor
  · rw [← eq]
    apply h.energy_lower aux hx lo
    exact (le_trans hz (mul_le_mul_of_nonneg_right cs (l2Norm_nonneg _))).trans_eq (by ring)
  · apply (min _ (centers_zero _ cp)).trans
    exact (h.energy_upper rp aux word bp hi).trans (half_le_self (sq_nonneg _))

theorem pair_range (rp : 1 ≤ R) (aux : Auxiliary (displacementBalls v) S R X A)
    {x y : G} (hx : x ≠ 1) (wx : x ∈ ball A (radiusScale k X^2))
    (wy : y ∈ ball A (radiusScale k X^2))
    (lo : X^2 ≤ b) (hi : b ≤ X^8) (cp : 0 ≤ c) (cs : c ≤ 1/4) (tp : 0 ≤ t) (ts : t ≤ 1) :
    lowerEnergy k X S ≤ pairEnergy v (referenceLaw h.regime aux.admissible) x y b c t ∧
      pairEnergy v (referenceLaw h.regime aux.admissible) x y b c t ≤ upperEnergy k X R := by
  have bp := (sq_nonneg _).trans lo
  refine ⟨(h.single_range rp aux hx wx lo hi cp cs).1.trans
    (singleEnergy_le_pair bp cp tp),?_⟩
  apply ((energy_saddle _ _ _ _ bp cp tp).2.1 _ (centers_zero _ cp)).trans
  have yb := mul_le_mul ts (h.energy_upper rp aux wy bp hi)
    (energy_nonneg _ _ _ bp _) zero_le_one
  unfold upperEnergy
  linarith only [yb,h.energy_upper rp aux wx bp hi]

end Critical
end BabaiDiameter
