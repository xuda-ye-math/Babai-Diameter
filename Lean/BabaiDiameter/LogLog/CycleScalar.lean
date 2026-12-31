import BabaiDiameter.LogLog.CycleScalarFourier

/-! The scalar cycle construction and its logarithmic Fourier interpolation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open CycleScalar

theorem cycle_scalar {m : ℕ} (hm : 4 ≤ m) :
    ∃ (q : ℕ → ℝ) (c : ℕ → ℂ) (α b : ℝ),
      q 0 = 1 ∧ q 1 = α ∧ q (m-1) = α ∧ 0 ≤ α ∧ α < 1 ∧
      1 / (100 * (m:ℝ)^3) ≤ 1 - α ∧
      (∀ i < m, 0 ≤ q i ∧ q i ≤ 1 ∧ ‖c i‖ ≤ 20 * Real.log m) ∧
      c 0 = -(b : ℂ) ∧ |b| ≤ 20 * Real.log m ∧
      2 * Real.log m / m ≤ -Real.log (1-α^2) - b ∧
      (∀ ζ : ℂ, ζ^m = 1 → ∃ y : ℝ, 1/(100*(m:ℝ)^3) ≤ y ∧ y ≤ 100*(m:ℝ) ∧
        (∑ i ∈ Finset.range m, (q i:ℂ)*ζ^i) = (y:ℂ) ∧
        (∑ i ∈ Finset.range m, c i*ζ^i) = (Real.log y:ℂ)) := by
  have mp : 0 < m := by omega
  have mr : 0 < (m:ℝ) := by exact_mod_cast mp
  let ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have root : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m mp.ne'
  obtain ⟨u,up,us,tail,gap⟩ := choice hm
  have pos : 0 < 1 - weight m u 1 := lt_of_lt_of_le (by positivity) gap
  have bound' := small hm root up us gap
  refine ⟨weight m u,fourier m u ω,weight m u 1,cost m u ω, first up.le _,rfl,
    symmetric hm u,(bound up.le us.le (by omega : 1 < m)).1,sub_pos.mp pos,?_,?_,
    constant _ _ _,?_,gain hm root up us tail gap,?_⟩
  · exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 100)
        (pow_pos mr 3).le)).trans gap
  · intro i hi
    obtain ⟨nn,le⟩ := bound up.le us.le hi
    exact ⟨nn,le,bound' i⟩
  · have e := bound' 0
    rwa [constant,norm_neg,Complex.norm_real,Real.norm_eq_abs] at e
  · intro ζ hz
    obtain ⟨lo,hi⟩ := range_value hm up us gap hz
    exact ⟨value m u ζ,lo,hi,spectrum up us mp hz,interpolate mp root u hz⟩

end BabaiDiameter.LogLog.Quantum
