import BabaiDiameter.LogLog.CycleMatrixBlocks

/-! Even and odd powers of the cycle, including the trace of the
compression to the doubled subspace. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (U : G →* Matrix I I ℂ) (x h : G)

theorem turn_even (i : ℕ) :
    turn U x h^(2*i) = fromBlocks (U (x^i)) 0 0 (U (h*x^i*h⁻¹)) := by
  induction i with
  | zero => simp [fromBlocks_one]
  | succ i ih =>
    rw [Nat.mul_succ,pow_add,ih,sq,turn,fromBlocks_multiply,fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,← map_mul]
    have a : x^i*(x*h⁻¹*h) = x^(i+1) := by rw [mul_assoc,inv_mul_cancel,mul_one,pow_succ]
    have b : h*x^i*h⁻¹*(h*(x*h⁻¹)) = h*x^(i+1)*h⁻¹ := by
      rw [pow_succ]
      group
    rw [a,b]

theorem turn_odd (i : ℕ) :
    turn U x h^(2*i+1) = fromBlocks 0 (U (x^(i+1)*h⁻¹)) (U (h*x^i)) 0 := by
  rw [pow_succ,turn_even,turn,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,← map_mul]
  rw [← mul_assoc,← pow_succ,mul_assoc (h*x^i),inv_mul_cancel,mul_one]

theorem turn_period {t : ℕ} (ht : x^t = 1) : turn U x h^(2*t) = 1 := by
  rw [turn_even,ht,mul_one,mul_inv_cancel,map_one,fromBlocks_one]

omit [DecidableEq J] in
theorem turn_trace_even (W : Matrix I J ℂ) (i : ℕ) :
    trace ((double W)ᴴ*turn U x h^(2*i)*double W) =
      (Wᴴ*U (x^i)*W).trace+(Wᴴ*U (h*x^i*h⁻¹)*W).trace := by
  rw [turn_even,double_trace]

omit [DecidableEq J] in
theorem turn_trace_odd (W : Matrix I J ℂ) (i : ℕ) :
    trace ((double W)ᴴ*turn U x h^(2*i+1)*double W) = 0 := by
  rw [turn_odd,double_trace]
  simp

omit [DecidableEq J] in
theorem turn_trace (W : Matrix I J ℂ) {t : ℕ} {K : ℝ}
    (reg : ∀ i : ℕ, 0 < i → i < t → ∀ z, z = x^i ∨ z = h*x^i*h⁻¹ →
      ‖trace (Wᴴ*U z*W)‖ ≤ (Fintype.card J:ℝ)/K^12)
    (i : ℕ) (ip : 0 < i) (it : i < 2*t) :
    ‖trace ((double W)ᴴ*turn U x h^i*double W)‖ ≤ (Fintype.card (J ⊕ J):ℝ)/K^12 := by
  rw [Fintype.card_sum,Nat.cast_add,add_div]
  rcases Nat.even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul,turn_trace_even]
    apply (norm_add_le _ _).trans
    exact add_le_add (reg j (by omega) (by omega) _ (Or.inl rfl))
      (reg j (by omega) (by omega) _ (Or.inr rfl))
  rw [turn_trace_odd,norm_zero]
  positivity

end Cycle
end BabaiDiameter.LogLog.Quantum
