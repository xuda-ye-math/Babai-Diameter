import BabaiDiameter.LogLog.OrderMeanRegular
import BabaiDiameter.LogLog.OrderMeanBlocks

/-! Remove the identity contribution before averaging. Sum over positive
powers of the cycle and charge every block to the same intersection event. -/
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

omit [Fintype J] in
theorem isolate (μ : Law Λ) (A : Λ → Matrix I I ℂ) (P : Matrix I J ℂ)
    (iso : Pᴴ*P = 1) (q : ℕ → ℝ) (start : q 0 = 1) {m : ℕ} (pos : 0 < m) :
    (∑ i, μ.mass i • (Pᴴ*(∑ j ∈ range m, q j • A i^j)*P - 1)) =
      ∑ j ∈ (range m).erase 0, q j • (∑ i, μ.mass i • (Pᴴ*A i^j*P)) := by
  have eq (i : Λ) : Pᴴ*(∑ j ∈ range m, q j • A i^j)*P - 1 =
      ∑ j ∈ (range m).erase 0, q j • (Pᴴ*A i^j*P) := by
    rw [sum_erase_eq_sub (mem_range.mpr pos),start,pow_zero,Matrix.mul_one,iso,one_smul]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [eq,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

omit [DecidableEq J] in
theorem sum_bound (A : ℕ → Matrix J J ℂ) (q : ℕ → ℝ)
    (bound : ∀ i < 2*t, 0 ≤ q i ∧ q i ≤ 1)
    (big : 10^30 ≤ K) (tu : (t:ℝ) ≤ K) {r b : ℝ} (rn : 0 ≤ r) (bn : 0 ≤ b)
    (pieces : ∀ j : ℕ, 0 < j → j < 2*t → (A j).frobeniusNorm^2 ≤ 2*(K^3*r*b)) :
    (∑ j ∈ (range (2*t)).erase 0, q j • A j).frobeniusNorm^2 ≤ r*K^8*b := by
  let S := (range (2*t)).erase 0
  have kp : 0 < K := by linarith only [big]
  have n : 0 ≤ 2*(K^3*r*b) := by positivity
  have le (j : ℕ) (hj : j ∈ S) : (q j • A j).frobeniusNorm ≤ √(2*(K^3*r*b)) := by
    obtain ⟨jp,jl⟩ := mem_erase.mp hj
    obtain ⟨a,c⟩ := bound _ (mem_range.mp jl)
    rw [frobeniusNorm_real_smul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (frobeniusNorm_nonneg _) c).trans
      (le_sqrt_of_sq_le (pieces _ (Nat.pos_of_ne_zero jp) (mem_range.mp jl)))
  have card : (S.card:ℝ) ≤ 2*K := by
    have h : S.card ≤ 2*t := card_erase_le.trans (card_range _).le
    exact (Nat.cast_le.mpr h).trans (by push_cast; exact mul_le_mul_of_nonneg_left tu (by norm_num))
  have total : (∑ j ∈ S, q j • A j).frobeniusNorm ≤ 2*K*√(2*(K^3*r*b)) := by
    apply (frobeniusNorm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ _ le).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (sqrt_nonneg _)
  have k3 : 8 ≤ K^3 := (show 8 ≤ K by linarith only [big]).trans
    (le_self_pow₀ (by linarith only [big]) (by decide))
  apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) total 2).trans
  rw [mul_pow,sq_sqrt n]
  linarith only [mul_le_mul_of_nonneg_right k3 (by positivity : 0 ≤ K^5*r*b)]

end Compression

theorem mean {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype Λ]
    (U : G →* Matrix I I ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (W : Matrix I J ℂ)
    (iso : Wᴴ*W=1) (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
    {K : ℝ} (big : 10^30 ≤ K) (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    {t : ℕ} (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K) (X H : Λ → G)
    (coeff : ∀ i j z z', Listed t (X i) (H i) z → Listed t (X j) (H j) z' → z ≠ z' →
      ‖trace (ρ*U (z⁻¹*z'))‖ ≤ 1/K^40) (μ : Law Λ) (q : ℕ → ℝ)
    (start : q 0=1) (bound : ∀ i < 2*t, 0 ≤ q i ∧ q i ≤ 1) :
    let P := Matrix.fromBlocks W 0 0 W
    let D := fun i => Pᴴ*(∑ j ∈ Finset.range (2*t), q j • (Quantum.Cycle.turn U (X i) (H i))^j)*P
    (∑ i, μ.mass i • (D i - 1)).frobeniusNorm^2 ≤ (Fintype.card J:ℝ)*K^8*
      (1/K^40 + μ.ex (fun i => μ.pr (fun j =>
        ∃ z, Listed t (X i) (H i) z ∧ Listed t (X j) (H j) z))) := by
  intro P D
  have kp : 0 < K := by linarith only [big]
  let A := fun i => Quantum.Cycle.turn U (X i) (H i)
  have isoP : Pᴴ*P = 1 := Quantum.Cycle.double_isometry iso
  have beta : 0 ≤ 1/K^40 + Compression.risk μ t X H :=
    add_nonneg (by positivity) (Compression.risk_nonneg μ)
  unfold D
  rw [Compression.isolate μ A P isoP q start (by omega : 0 < 2*t)]
  exact Compression.sum_bound _ q bound big tu (Nat.cast_nonneg _) beta
    (Compression.piece uni iso st kp dom coeff μ)

end BabaiDiameter.LogLog.Orders
