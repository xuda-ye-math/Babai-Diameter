import BabaiDiameter.LogLog.WindowBaseScale
import BabaiDiameter.LogLog.Cutoff

/-! Normalizing a cutoff vector and detecting elements by overlap of its support. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Base
open Real Finset Matrix Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {S : Finset G} {X k : ℝ}
local notation "Q" => radiusScale k X

theorem overlap {v : G → ℝ} (norm : l2Norm v = 1) {r : ℝ} (rp : 0 ≤ r)
    (support : ∀ y, y ∉ ball S r → v y = 0) (g : G) (move : displacement v g < 1) :
    g ∈ ball S (2 * r) := by
  by_contra miss
  have cmp (y : G) : v y ^ 2 ≤ (v (g⁻¹ * y) - v y) ^ 2 := by
    by_cases out : y ∈ ball S r
    · have zero : v (g⁻¹ * y) = 0 := by
        apply support
        intro inside
        have step := mem_ball_mul rp rp out (mem_ball_inv inside)
        rw [show y * (g⁻¹ * y)⁻¹ = g by group, ← two_mul] at step
        exact miss step
      rw [zero, zero_sub, neg_sq]
    rw [support _ out, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have h : l2Norm v ^ 2 ≤ displacement v g ^ 2 := by
    rw [displacement, l2Norm_sq_real, l2Norm_sq_real]
    exact sum_le_sum fun y _ => cmp y
  rw [norm] at h
  exact move.not_ge (le_of_sq_le_sq h (l2Norm_nonneg _))

theorem normalized [Nontrivial G] (adm : Admissible S) {d b t : ℝ}
    (dp : 0 < d) (b1 : 1 ≤ b) (fit : t ≤ d)
    (vol : log ((ball S d).card : ℝ) ≤ X) (room : 2 * ((countStep X : ℝ) * (2 * b)) ≤ t) :
    ∃ v : G → ℝ, l2Norm v = 1 ∧ (∀ s ∈ S, displacement v s ≤ 3 / b) ∧
      (∀ g, displacement v g < 1 → g ∈ ball S t) := by
  have bp : 0 < b := zero_lt_one.trans_le b1
  have vol' : volume S (exp (log d)) ≤ X := by rwa [exp_log dp]
  have cost : (countStep X : ℝ) * (2 * b) ≤ exp (log d) := by
    rw [exp_log dp]
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans (room.trans fit)
  obtain ⟨R, hr, h, dbl⟩ := small_doubling vol' bp cost
  obtain ⟨v, _, supp, len, move⟩ := cone adm.generates b1 hr dbl
  have p : 0 < l2Norm v := lt_of_lt_of_le (by positivity) len
  let w := (l2Norm v)⁻¹ • v
  have norm : l2Norm w = 1 := by
    unfold w
    rw [l2Norm_real_smul, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  refine ⟨w, norm, ?_, ?_⟩
  · intro s hs
    unfold w
    rw [displacement_smul, abs_of_pos (inv_pos.mpr p)]
    apply (mul_le_of_le_one_right (inv_pos.mpr p).le (move _ hs)).trans
    rw [inv_le_iff_one_le_mul₀ p, div_mul_eq_mul_div, le_div_iff₀ bp]
    linarith only [len, bp]
  · have inc : 2 * (R + 2 * b) ≤ t :=
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans room
    have supp' (y : G) (out : y ∉ ball S (R + 2 * b)) : w y = 0 := by
      simp only [w, Pi.smul_apply, smul_eq_mul, supp y out, mul_zero]
    exact fun g hg => ball_mono inc (overlap norm (by positivity) supp' g hg)

theorem cutoff_initial [Nontrivial G] (reg : Regime k X) (adm : Admissible S)
    (vol : log ((ball S (Q ^ 3000)).card : ℝ) ≤ X) :
    ∃ v : G → ℝ, l2Norm v = 1 ∧ (∀ s ∈ S, displacement v s ≤ 3 / Q ^ 1900) ∧
      (∀ g, displacement v g < 1 → g ∈ ball S (Q ^ 1902)) := by
  have qp := zero_lt_one.trans_le (qone reg)
  exact normalized adm (by positivity : 0 < Q ^ 3000) (one_le_pow₀ (qone reg))
    (pow_le_pow_right₀ (qone reg) (by decide : 1902 ≤ 3000)) vol (cone_radius reg)

end BabaiDiameter.LogLog.Window.Base
