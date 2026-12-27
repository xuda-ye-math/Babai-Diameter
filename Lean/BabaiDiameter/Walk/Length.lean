import BabaiDiameter.Walk.Tails

/-! A single step is short except on an event small enough for the longest walk. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN

theorem Regime.long_path_bound {k X b : ℝ} (h : Regime k X) (hb : b ≤ X^8) :
    exp (b - X^12/2) ≤ 1 / radiusScale k X ^ 1000 := by
  rw [radiusScale,← exp_nat_mul,Nat.cast_ofNat,one_div,← exp_neg,exp_le_exp]
  have t : 3000 ≤ X^4 := by
    linarith only [h.large,le_self_pow₀ h.xpos (by decide : 4 ≠ 0)]
  linarith only [hb,h.parameter_bounds.2,mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ X^8),
    pow_le_pow_right₀ h.xpos (by decide : 2 ≤ 8),sq_nonneg X]

namespace FailedWindow.Selected
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

include s in
theorem orbit_length {ν : Law G} (hd : Dominated ν h.reference (exp (gridCap X (j+1))))
    {x : G} (hx : x ∈ ball A (radiusScale k X ^ 2)) :
    (signedOrbit ν x).pr (fun g => g ∉ ball A (radiusScale k X ^ 205)) ≤
      1 / radiusScale k X ^ 1000 := by
  classical
  have reg := h.critical.regime
  have qp := h.critical.radius_exceeds
  have len : 2 * pathBudget k X + radiusScale k X ^ 2 ≤ radiusScale k X ^ 205 := by
    apply reg.short_conjugate_length.trans
    have le : 3 ≤ radiusScale k X ^ 4 := by
      linarith only [reg.scale_large,le_self_pow₀ qp.le (by decide : 4 ≠ 0)]
    rw [show radiusScale k X ^ 205 = radiusScale k X ^ 4 * radiusScale k X ^ 201 by ring]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  let D := ball A (radiusScale k X ^ 205)
  have even (g : G) : (if g⁻¹ ∉ D then (1:ℝ) else 0) = if g ∉ D then 1 else 0 := by
    have iff : g⁻¹ ∈ D ↔ g ∈ D := (wordBalls A).inv_iff
    simp only [iff]
  rw [Law.pr_eq,signedOrbit_even _ _ _ even,← Law.pr_eq]
  apply le_trans _ ((reference_tail reg h.aux.admissible (t:=X^12) hd).trans
    (reg.long_path_bound (reg.usable_grid (Nat.succ_le_succ s.cap.le)).2.1))
  exact ν.pr_mono fun _ neg hg => neg ((wordBalls A).mono len
    ((wordBalls A).conjugate reg.pathBudget_pos.le (sq_nonneg _) hg hx))

theorem step_length :
    s.stepLaw.pr (fun g => g ∉ ball A (radiusScale k X ^ 205)) ≤ 1 / radiusScale k X ^ 1000 := by
  classical
  let E := fun g => g ∉ ball A (radiusScale k X ^ 205)
  let p := 1 / radiusScale k X ^ 1000
  have hi := (h.witness_spec s.depth.le).1
  have hs := (h.witness_spec s.depth).1
  have a : s.components.main.pr E ≤ p := s.orbit_length s.principal_next hs
  have b : s.components.other.pr E ≤ p := s.orbit_length s.secondary_next hi
  have c : s.components.first.pr E ≤ p := s.orbit_length s.principal_next hi
  have d : s.components.second.pr E ≤ p := s.orbit_length s.translated_next hi
  have e : s.components.third.pr E ≤ p := s.orbit_length s.primaryVisits_cap hi
  have l : s.components.fourth.pr E ≤ p := s.orbit_length s.translatedVisits_cap hi
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (stepWeight_min k X m))
  change stepWeight k X m * s.stepLaw.pr E ≤ stepWeight k X m * p
  simp only [Law.pr_eq] at a b c d e l ⊢
  rw [s.step_ex, stepWeight,normalizer]
  linarith only [a,mul_le_mul_of_nonneg_left b (weight_pos m).le,
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add c d) e) l)
      (minorWeight_pos k X).le]

end FailedWindow.Selected
end BabaiDiameter
