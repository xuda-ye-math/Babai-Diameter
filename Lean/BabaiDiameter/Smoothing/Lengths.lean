import BabaiDiameter.Smoothing.Geometric
import BabaiDiameter.Walk.Variation

/-! Moments of a subadditive displacement at a geometric stopping time.
The estimates use renewal and do not require a law on infinite paths. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] [Fintype G] {σ : Law G} {a R : ℝ}

theorem scaled_renewal (σ : Law G) (ha : 1 < a) (f : G → ℝ) :
    a * (geometric σ ha).ex f =
      f 1 + (a-1) * (convolve σ (geometric σ ha)).ex f := by
  have ap := zero_lt_one.trans ha
  rw [geometric_renewal σ ha f,survival]
  field_simp

theorem geometric_mean_le (ha : 1 < a) (f : G → ℝ) (f1 : f 1 = 0)
    (sub : ∀ g h, f (g*h) ≤ f g + f h) (hs : ∀ s ∈ σ.support, f s ≤ R) :
    (geometric σ ha).ex f ≤ (a-1)*R := by
  let ν := geometric σ ha
  have le : (convolve σ ν).ex f ≤ R + ν.ex f := by
    rw [ex_convolve]
    apply Law.ex_le_const_support
    intro s h
    apply le_trans (ν.ex_mono fun g => (sub s g).trans (add_le_add_left (hs s h) _))
    rw [Law.ex_add,Law.ex_const]
  have eq := scaled_renewal σ ha f
  rw [f1,zero_add] at eq
  unfold ν at le
  linarith only [eq,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ha.le)]

theorem geometric_second_le (ha : 1 < a) (rp : 0 ≤ R) (f : G → ℝ) (nn : ∀ g, 0 ≤ f g)
    (f1 : f 1 = 0) (sub : ∀ g h, f (g*h) ≤ f g + f h)
    (hs : ∀ s ∈ σ.support, f s ≤ R) :
    ((geometric σ ha).ex fun g => f g ^ 2) ≤ 2 * (a*R)^2 := by
  let ν := geometric σ ha
  have le : ((convolve σ ν).ex fun g => f g ^ 2) ≤
      R^2 + 2 * R * ν.ex f + ν.ex (fun g => f g ^ 2) := by
    rw [ex_convolve]
    apply Law.ex_le_const_support
    intro s h
    apply le_trans (b:=ν.ex fun g => R^2 + 2*R*f g + f g^2)
    · apply ν.ex_mono
      intro g
      rw [← add_sq]
      exact pow_le_pow_left₀ (nn _) ((sub _ _).trans (add_le_add_left (hs s h) _)) 2
    rw [Law.ex_add,Law.ex_add,Law.ex_const,Law.ex_const_mul]
  have eq := scaled_renewal σ ha (fun g => f g^2)
  rw [f1,zero_pow (by decide : 2 ≠ 0),zero_add] at eq
  have low := sub_nonneg.mpr ha.le
  have est := mul_le_mul_of_nonneg_left (geometric_mean_le ha f f1 sub hs)
    (mul_nonneg low rp)
  unfold ν at le
  linarith only [eq,mul_le_mul_of_nonneg_left le low,est,mul_nonneg low (sq_nonneg R),sq_nonneg R]

theorem geometric_displacement (ha : 1 < a) (rp : 0 ≤ R) (v : G → ℝ)
    (hs : ∀ s ∈ σ.support, displacement v s ≤ R) :
    (geometric σ ha).ex (displacement v) ≤ a*R ∧
      stepEnergy (geometric σ ha) v ≤ 2 * (a*R)^2 := by
  have one : displacement v 1 = 0 := by simp [displacement,l2Norm_def]
  exact ⟨(geometric_mean_le ha _ one (displacement_mul v) hs).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) rp),
    geometric_second_le ha rp _ (fun _ => l2Norm_nonneg _) one (displacement_mul v) hs⟩

end BabaiDiameter
