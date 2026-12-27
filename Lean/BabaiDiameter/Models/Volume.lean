import BabaiDiameter.Models.Packing
import BabaiDiameter.Models.Parameters

/-! Endpoint separation on the interval [Q^20,Q^30] forces large volume
on the original displacement ball. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Real Vtlean.NonVN

def ManyEndpoints {G : Type*} [Group G] (A : Finset G) (U : BallSystem G) (X Q F : ℝ)
    (r : ℕ) : Prop :=
  ∀ l : ℝ, Q^20 ≤ l → l ≤ Q^30 →
    let t := √(X^10*l*F)
    ∃ D : Finset G, D.Nonempty ∧ (r:ℝ)/2000 ≤ log (D.card : ℝ) ∧
      D ⊆ ball A (X^10*l*Q^205) ∧ D ⊆ U.sets (100*t) ∧
      ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹ * y ∉ U.sets (t/2000)

namespace Regime
variable {k X : ℝ} (h : Regime k X)
include h

theorem parameter_positive : 0 < k * log X := mul_pos (by linarith [h.lower]) h.log_pos

theorem packing_scales {i : ℕ} (hi : i < ⌊k * log X / 50⌋₊ + 1) :
    radiusScale k X^20 ≤ (10:ℝ)^(16*i) * radiusScale k X^20 ∧
    (10:ℝ)^(16*i) * radiusScale k X^20 ≤ radiusScale k X^30 := by
  have qp : 0 < radiusScale k X := exp_pos _
  refine ⟨le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)), ?_⟩
  have up := h.parameter_positive
  have iupper := (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans
    (Nat.floor_le (by positivity : 0 ≤ k * log X / 50))
  have bound : (10:ℝ)^(16*i) ≤ radiusScale k X^10 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_ofNat,radiusScale,log_exp]
    linarith only [up,iupper,mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 10))
      (Nat.cast_nonneg (α := ℝ) i)]
  exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ radiusScale k X^20)).trans_eq
    (pow_add _ 10 20).symm

theorem packing_length :
    ((⌊k * log X / 50⌋₊+1:ℕ):ℝ) * radiusScale k X^236 ≤ radiusScale k X^250 := by
  have up := h.parameter_positive
  have qp : 1 ≤ radiusScale k X := by linarith [h.scale_large]
  have num : ((⌊k * log X / 50⌋₊+1:ℕ):ℝ) ≤ radiusScale k X := by
    rw [Nat.cast_succ]
    unfold radiusScale
    linarith only [Nat.floor_le (by positivity : 0 ≤ k * log X/50), up, add_one_le_exp (k * log X)]
  have l := mul_le_mul_of_nonneg_right num (pow_nonneg (zero_le_one.trans qp) 236)
  rw [← pow_succ'] at l
  exact l.trans (pow_le_pow_right₀ qp (by decide))

theorem packing_word {l : ℝ} (ll : radiusScale k X^20 ≤ l) (lu : l ≤ radiusScale k X^30) :
    X^10*l*radiusScale k X^205 ≤ radiusScale k X^236 := by
  have qp : 0 < radiusScale k X := exp_pos _
  have lp : 0 ≤ l := (pow_nonneg qp.le _).trans ll
  have base : X^10 ≤ radiusScale k X := h.dominates_fixed (by norm_num)
  calc
    _ ≤ radiusScale k X * radiusScale k X^30 * radiusScale k X^205 := by gcongr
    _ = _ := by ring

theorem endpoint_volume {G : Type*} [Group G] {A : Finset G} (U : BallSystem G)
    {F : ℝ} (fp : 0 < F) {r : ℕ} (many : ManyEndpoints A U X (radiusScale k X) F r) :
    (r:ℝ) * (k * log X) / 100000 ≤ log ((ball A (radiusScale k X^250)).card : ℝ) := by
  let Q := radiusScale k X
  let n := ⌊k * log X / 50⌋₊ + 1
  have xp := h.positive
  have qp : 0 < Q := exp_pos _
  have lower : (r:ℝ) * (k * log X) / 100000 ≤ (n:ℝ)*(r/2000) := by
    have le : k * log X / 50 ≤ (n:ℝ) := by
      rw [show (n:ℝ) = (⌊k * log X / 50⌋₊:ℝ) + 1 by simp [n]]
      exact (Nat.lt_floor_add_one _).le
    linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) r)]
  refine lower.trans (packing_volume (wordBalls A) U (by positivity : 0 ≤ Q^236)
    (by positivity : 0 < √(X^10*Q^20*F)) n h.packing_length ?_)
  intro i hi
  obtain ⟨ll,lu⟩ := h.packing_scales hi
  obtain ⟨D,ne,card,sub,bd,sep⟩ := many _ ll lu
  have eq : √(X^10*((10:ℝ)^(16*i) * Q^20)*F) = 10^(8*i) * √(X^10*Q^20*F) := by
    rw [← sqrt_sq (by positivity : 0 ≤ (10:ℝ)^(8*i)), ← sqrt_mul (by positivity),
      ← pow_mul, show 8*i*2 = 16*i by omega]
    congr 1
    ring
  change D ⊆ U.sets (100*√(X^10*((10:ℝ)^(16*i) * Q^20)*F)) at bd
  rw [eq] at bd
  change ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ U.sets (√(X^10*((10:ℝ)^(16*i) * Q^20)*F)/2000) at sep
  rw [eq] at sep
  exact ⟨D,ne,card,sub.trans (ball_mono (h.packing_word ll lu)),bd,sep⟩

end Regime
end BabaiDiameter
