import BabaiDiameter.LogLog.OrderMeanGram

/-! Rotate each trace to the positive real ray and apply the norm
bound on a single list position. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder

namespace Compression

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype Λ]
  {W : Matrix I J ℂ} {ρ : Matrix I I ℂ} {K : ℝ} {t : ℕ} {X H : Λ → G}
  {U : G →* Matrix I I ℂ}

theorem phase (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (a*z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0,by simp,by simp [h]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,by rw [div_mul_cancel₀ _ h,Complex.ofReal_re]⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr h)]

theorem align (μ : Law Λ) (A : Λ → Matrix J J ℂ) :
    ∃ a : Λ → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧
      (μ.ex (fun i => ‖(A i).trace‖))^2 ≤ (Fintype.card J:ℝ) *
        (∑ i, μ.mass i • (a i • A i)).frobeniusNorm^2 := by
  choose a an eq using fun i => phase (A i).trace
  let D := ∑ i, μ.mass i • (a i • A i)
  have repr : D.trace.re = μ.ex (fun i => ‖(A i).trace‖) := by
    simp only [D,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,
      Law.ex_eq_sum_mass,eq]
  have cs := norm_trace_mul_le_frobeniusNorm (1 : Matrix J J ℂ) D
  rw [Matrix.one_mul,frobeniusNorm_one] at cs
  have le := repr.symm.le.trans ((Complex.re_le_norm _).trans cs)
  refine ⟨a,an,?_⟩
  apply (pow_le_pow_left₀ (μ.ex_nonneg _ (fun _ => norm_nonneg _)) le 2).trans_eq
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]

theorem arithmetic {u r : ℝ} (big : 10^30 ≤ K) (rp : 0 < r)
    (sq : u^2 ≤ r*(K^3*r*(1/K^40 + 1/K^40))) :
    u ≤ 1/(4*K) * (r/K^12) := by
  have k : 32 ≤ K := (by norm_num : (32:ℝ) ≤ 10^30).trans big
  have kp : 0 < K := by linarith only [k]
  have q : 32 ≤ K^11 := k.trans (le_self_pow₀ (by linarith only [k]) (by decide))
  apply le_of_sq_le_sq (sq.trans _) (by positivity)
  field_simp
  linarith only [q]

theorem position [Nonempty J] (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (iso : Wᴴ*W = 1)
    (st : Quantum.State ρ) (big : 10^30 ≤ K)
    (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    (coeff : ∀ i j z z', Listed t (X i) (H i) z → Listed t (X j) (H j) z' → z ≠ z' →
      ‖trace (ρ*U (z⁻¹*z'))‖ ≤ 1/K^40)
    (μ : Law Λ) (tiny : ∀ z, μ.pr (fun i => Listed t (X i) (H i) z) ≤ 1/K^40)
    (Z : Λ → G) (listed : ∀ i, Listed t (X i) (H i) (Z i)) :
    μ.pr (fun i => (Fintype.card J:ℝ)/K^12 < ‖trace (Wᴴ*U (Z i)*W)‖) ≤ 1/(4*K) := by
  have kp : 0 < K := by linarith only [big]
  have rp : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have same : μ.ex (fun i => μ.pr (fun j => Z i = Z j)) ≤ 1/K^40 := by
    apply μ.ex_le_const
    intro i
    exact (μ.pr_mono fun j eq => eq.symm ▸ listed j).trans (tiny (Z i))
  obtain ⟨a,an,tr⟩ := align μ (fun i => Wᴴ*U (Z i)*W)
  have cost := block uni iso st kp dom coeff μ Z listed a an
  refine (μ.pr_gt_le (fun i => norm_nonneg _) (by positivity)).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  apply arithmetic big rp
  exact tr.trans (mul_le_mul_of_nonneg_left (cost.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl same) (by positivity))) rp.le)

end Compression
end BabaiDiameter.LogLog.Orders
