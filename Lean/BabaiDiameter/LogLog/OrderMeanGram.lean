import BabaiDiameter.LogLog.OrderPairs
import BabaiDiameter.LogLog.CycleMatrix

/-! The compressed average at a single group-valued position. Trace
coefficients control its squared norm by the collision probability. -/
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

omit [DecidableEq I] in
theorem compress (iso : Wᴴ*W = 1) (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    (D : Matrix I I ℂ) :
    (Wᴴ*D*W).frobeniusNorm^2 ≤ K^3*(Fintype.card J:ℝ) * (ρ*(Dᴴ*D)).trace.re := by
  have op := opNorm_le_one_of_isometry iso
  have le : (Wᴴ*D*W).frobeniusNorm ≤ (D*W).frobeniusNorm := by
    rw [Matrix.mul_assoc]
    exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (frobeniusNorm_nonneg _) ((opNorm_conjTranspose _).le.trans op))
  apply ((sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mpr le).trans
  rw [frobeniusNorm_sq_eq_re_trace,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Dᴴ,trace_mul_comm,Matrix.mul_assoc]
  have h := (posSemidef_conjTranspose_mul_self D).re_trace_mul_le_of_le dom
  rw [Matrix.mul_smul,trace_smul,RCLike.re_to_complex,RCLike.re_to_complex,
    Complex.smul_re,smul_eq_mul,
    trace_mul_comm (Dᴴ*D) ρ] at h
  exact h

omit [DecidableEq I] in
theorem gram (ρ : Matrix I I ℂ) (μ : Law Λ) (A : Λ → Matrix I I ℂ) :
    let D := ∑ i, μ.mass i • A i
    (ρ*(Dᴴ*D)).trace.re =
      μ.ex (fun i => μ.ex fun j => (ρ*((A i)ᴴ*A j)).trace.re) := by
  intro D
  unfold D
  rw [conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum,
    Law.ex_eq_sum_mass]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Matrix.mul_sum,trace_sum,Complex.re_sum,Law.ex_eq_sum_mass,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,
    smul_eq_mul]

theorem entry (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (st : Quantum.State ρ)
    (x y : G) (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (off : x ≠ y → ‖trace (ρ*U (x⁻¹*y))‖ ≤ 1/K^40) :
    (ρ*((a • U x)ᴴ*(b • U y))).trace.re ≤ 1/K^40 + (if x=y then 1 else 0) := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,Quantum.Plateau.unit_inv uni,← map_mul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_star,norm_mul]
  apply (mul_le_of_le_one_left (by positivity) ha).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hb).trans
  split
  · rename_i e
    rw [e,inv_mul_cancel,map_one,Matrix.mul_one,st.2,norm_one]
    exact le_add_of_nonneg_left (by positivity)
  · rename_i ne
    rw [add_zero]
    exact off ne

theorem block (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (iso : Wᴴ*W = 1)
    (st : Quantum.State ρ) (kp : 0 < K) (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    (coeff : ∀ i j z z', Listed t (X i) (H i) z → Listed t (X j) (H j) z' → z ≠ z' →
      ‖trace (ρ*U (z⁻¹*z'))‖ ≤ 1/K^40)
    (μ : Law Λ) (Z : Λ → G) (listed : ∀ i, Listed t (X i) (H i) (Z i))
    (a : Λ → ℂ) (a1 : ∀ i, ‖a i‖ ≤ 1) :
    (∑ i, μ.mass i • (a i • (Wᴴ*U (Z i)*W))).frobeniusNorm^2 ≤
      K^3*(Fintype.card J:ℝ) *
        (1/K^40 + μ.ex (fun i => μ.pr (fun j => Z i = Z j))) := by
  let A (i : Λ) := a i • U (Z i)
  let D := ∑ i, μ.mass i • A i
  have eq : Wᴴ*D*W = ∑ i, μ.mass i • (a i • (Wᴴ*U (Z i)*W)) := by
    simp only [D,A,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [← eq]
  apply (compress iso dom D).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [gram ρ μ A]
  have le (i j : Λ) : (ρ*((A i)ᴴ*A j)).trace.re ≤ 1/K^40 + (if Z i=Z j then 1 else 0) :=
    entry uni st _ _ _ _ (a1 i) (a1 j) (coeff i j _ _ (listed i) (listed j))
  apply (μ.ex_mono (fun i => μ.ex_mono (le i))).trans_eq
  simp only [Law.ex_add,Law.ex_const]
  rfl

end Compression
end BabaiDiameter.LogLog.Orders
