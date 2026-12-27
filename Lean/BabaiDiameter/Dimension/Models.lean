import BabaiDiameter.Dimension.Allowance
import BabaiDiameter.Dimension.Capacity
import BabaiDiameter.Segment.Endpoints

/-! Local models with all size, separation and domain estimates needed later. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
variable {G : Type*} [Group G] [Fintype G] {k X R : ℝ} {S : Finset G} {v : G → ℝ}
  {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}

structure ModelAt (v : G → ℝ) (k X R : ℝ) (M : G → Matrix (Fin d) (Fin d) ℂ) : Prop where
  pos : 0 < d
  small : (d:ℝ) ≤ X^2
  model : LocalModel (dispBall v R) (1 / radiusScale k X^9) M
  separated : Separated (dispBall v R) (1/20000) M

theorem Regime.precision {n : ℕ} (h : Regime k X) (hn : n ≤ 10^20) :
    1 / radiusScale k X ^ 9 ≤ 1 / X ^ n :=
  one_div_le_one_div_of_le (pow_pos h.positive _)
    ((h.dominates_fixed hn).trans
      (le_self_pow₀ (by linarith [h.scale_large]) (by decide)))

theorem ModelAt.volume (m : ModelAt v k X R M) (h : Regime k X)
    {D : Finset G} (ne : D.Nonempty) (sub : D ⊆ dispBall v R)
    (diff : ∀ x ∈ D, ∀ y ∈ D, x⁻¹*y ∈ dispBall v R) :
    log (D.card:ℝ) ≤ 36*(d:ℝ)^2 := by
  have acc : 1 / radiusScale k X ^ 9 ≤ 1 / 100000 := by
    apply le_trans (h.precision (n:=1) (by decide))
    rw [pow_one]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.large])
  have cap := m.model.capacity m.separated acc sub diff
  have le := log_le_log (Nat.cast_pos.mpr (card_pos.mpr ne)) (Nat.cast_le.mpr cap)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at le
  exact le.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))

noncomputable def longRadius (k X : ℝ) (S : Finset G) :=
  budgetRadius k X S * exp (-(1000 * (k * log X)))

namespace Critical
variable [IsSimpleGroup G] (h : Critical k X S v)
include h

theorem models_at (large : 10^132 ≤ k) :
    (∃ (d : ℕ) (M : G → Matrix (Fin d) (Fin d) ℂ),
      ModelAt v k X (radiusScale k X^40) M ∧
      (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) ∧
    (∃ (d : ℕ) (M : G → Matrix (Fin d) (Fin d) ℂ), ModelAt v k X (longRadius k X S) M) := by
  classical
  obtain ⟨short,long⟩ := h.models large
  have low : 1 ≤ radiusScale k X^40 := one_le_pow₀ h.radius_exceeds.le
  obtain ⟨lo,hi⟩ := h.window_volume low
  obtain ⟨d,dp,db,sharp,U,u,sep⟩ := short.unpack h.regime lo hi
  obtain ⟨lo',hi'⟩ := h.window_volume (low.trans h.radii_fit)
  obtain ⟨m,mp,mb,-,V,t,sep'⟩ := long.unpack h.regime lo' hi'
  exact ⟨⟨d,U,⟨dp,db,u,sep⟩,h.short_dimension sharp⟩,⟨m,V,mp,mb,t,sep'⟩⟩

omit [IsSimpleGroup G] in
theorem letters_capacity (model : ModelAt v k X (radiusScale k X^40) M) :
    log (S.card:ℝ) ≤ 36*(d:ℝ)^2 := by
  have le : 2 ≤ radiusScale k X^40 := h.regime.scale_two.trans
    (le_self_pow₀ h.radius_exceeds.le (by decide))
  have sub : S ⊆ (displacementBalls v).sets 1 := h.first.le
  apply model.volume h.regime ⟨1,h.optimal.1.unit⟩
    (sub.trans ((displacementBalls v).mono (by linarith : 1 ≤ radiusScale k X^40)))
  intro x hx y hy
  exact (displacementBalls v).mono (by linarith : 1+1 ≤ radiusScale k X^40)
    ((displacementBalls v).diff zero_le_one zero_le_one (sub hx) (sub hy))

theorem letters_lower (large : 10^132 ≤ k) :
    (k*log X)^2 ≤ 10^13 * log (S.card:ℝ) * allowance X^2 := by
  obtain ⟨d,M,model,dim⟩ := (h.models_at large).1
  have cap := h.letters_capacity model
  have up := h.scale_pos
  have hp := h.optimal.1.positive
  have ap := h.regime.allowance_one
  have a := pow_le_pow_left₀ (by positivity) dim 2
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right cap (sq_nonneg (k*log X)),a,
    sq_nonneg (log (S.card:ℝ)*allowance X)]

theorem dimension_le_letters (large : 10^132 ≤ k)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) :
    (d:ℝ) ≤ log (S.card:ℝ) := by
  have a := h.regime.allowance_bound (n:=1) (by decide)
  rw [pow_one] at a
  apply le_of_mul_le_mul_right _ h.scale_pos
  refine dim.trans ?_
  rw [mul_comm 300001,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.optimal.1.positive.le
  exact mul_le_mul (by linarith only [large]) a (exp_pos _).le (by linarith only [large])

end Critical
end BabaiDiameter
