import BabaiDiameter.LogLog.CycleMatrixMoments

/-! The two edge moments together are the forward and backward shifted
moments, up to the leakage of the edges through the compression. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {m : ℕ} {K α : ℝ} {A : Matrix I I ℂ} {P : Matrix I J ℂ}
  (iso : Pᴴ*P = 1)
  (small : ∀ i : ℕ, 0 < i → i < m → ‖trace (Pᴴ*A^i*P)‖ ≤ (Fintype.card J:ℝ)/K^12)
  (q : ℕ → ℝ) (bound : ∀ i < m, 0 ≤ q i ∧ q i ≤ 1)

include iso small bound in
theorem forward (period : A^m = 1) (mp : 1 < m) (last : q (m-1) = α) :
    α*Fintype.card J - m*((Fintype.card J:ℝ)/K^12) ≤
      (trace (Pᴴ*(A*(∑ i ∈ range m, q i • A^i))*P)).re := by
  have h := real_deviation (n:=Fintype.card J) (ε:=(Fintype.card J:ℝ)/K^12)
    (fun i => trace (Pᴴ*(A*A^i)*P)) q (show m-1 < m by omega)
    (by rw [← pow_succ',Nat.sub_add_cancel (by omega),period]; exact trace_one_compression iso)
    (fun i hi ne => by rw [← pow_succ']; exact small (i+1) (by omega) (by omega))
    bound (by positivity)
  rw [last] at h
  rw [moment_left]
  linarith only [(abs_le.mp h).1]

include iso small bound in
theorem backward (uni : A ∈ unitaryGroup I ℂ) (mp : 1 < m) (first : q 1 = α) :
    α*Fintype.card J - m*((Fintype.card J:ℝ)/K^12) ≤
      (trace (Pᴴ*(Aᴴ*(∑ i ∈ range m, q i • A^i))*P)).re := by
  have u : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp uni
  have t (i : ℕ) (hi : i < m) (ne : i ≠ 1) :
      ‖trace (Pᴴ*(Aᴴ*A^i)*P)‖ ≤ (Fintype.card J:ℝ)/K^12 := by
    cases i with
    | zero =>
      have s := small 1 (by decide) mp
      rw [pow_one] at s
      have e : Pᴴ*Aᴴ*P = (Pᴴ*A*P)ᴴ := by
        rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [pow_zero,Matrix.mul_one,e,trace_conjTranspose,norm_star]
      exact s
    | succ i =>
      rw [pow_succ',← Matrix.mul_assoc Aᴴ A,u,Matrix.one_mul]
      exact small i (by omega) (by omega)
  have h := real_deviation (fun i => trace (Pᴴ*(Aᴴ*A^i)*P)) q mp
    (by rw [pow_one,u]; exact trace_one_compression iso) t bound (by positivity)
  rw [first] at h
  rw [moment_left]
  linarith only [(abs_le.mp h).1]

omit [DecidableEq I] [DecidableEq J] in
theorem trace_linear (P : Matrix I J ℂ) (X Y C : Matrix I I ℂ) :
    (trace (Pᴴ*((X+Y)*C)*P)).re =
    (trace (Pᴴ*(X*C)*P)).re + (trace (Pᴴ*(Y*C)*P)).re := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]

include iso bound in
theorem charge (uni : A ∈ unitaryGroup I ℂ) {X : Matrix I I ℂ}
    (le : (P*Pᴴ*X-X*(P*Pᴴ)).frobeniusNorm ≤ 2*√(Fintype.card J:ℝ)/K^20) :
    let C := ∑ i ∈ range m, q i • A^i
    (trace (Pᴴ*(X*C)*P)).re - m*(2*(Fintype.card J:ℝ)/K^20) ≤
      (trace ((Pᴴ*X*P)*(Pᴴ*C*P))).re := by
  have h (i : ℕ) (hi : i ∈ range m) :
      q i*(trace (Pᴴ*(X*A^i)*P)).re-2*(Fintype.card J:ℝ)/K^20 ≤
        q i*(trace ((Pᴴ*X*P)*(Pᴴ*A^i*P))).re := by
    have e := (abs_le.mp (trace_error iso (pow_mem uni i) le)).1
    obtain ⟨a,b⟩ := bound i (mem_range.mp hi)
    linarith only [mul_le_mul_of_nonneg_left e a,mul_le_of_le_one_left
      (by positivity : 0 ≤ 2*(Fintype.card J:ℝ)/K^20) b]
  have t := sum_le_sum h
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at t
  dsimp only
  rw [moment_left,moment_product]
  exact t

include iso small bound in
theorem match_edges (uni : A ∈ unitaryGroup I ℂ) (period : A^m = 1) (mp : 1 < m)
    (first : q 1 = α) (last : q (m-1) = α)
    {X Y : Matrix I I ℂ} (edges : X+Y = A+Aᴴ)
    (leX : (P*Pᴴ*X-X*(P*Pᴴ)).frobeniusNorm ≤ 2*√(Fintype.card J:ℝ)/K^20)
    (leY : (P*Pᴴ*Y-Y*(P*Pᴴ)).frobeniusNorm ≤ 2*√(Fintype.card J:ℝ)/K^20) :
    let D := Pᴴ*(∑ i ∈ range m, q i • A^i)*P
    2*α*Fintype.card J - 2*m*((Fintype.card J:ℝ)/K^12) -
      2*m*(2*(Fintype.card J:ℝ)/K^20) ≤
      (trace ((Pᴴ*X*P)*D)).re + (trace ((Pᴴ*Y*P)*D)).re := by
  have h := add_le_add (forward iso small q bound period mp last)
    (backward iso small q bound uni mp first)
  rw [← trace_linear,← edges,trace_linear] at h
  have a := charge iso q bound uni leX
  have b := charge iso q bound uni leY
  dsimp only at a b ⊢
  linarith only [a,b,h]

end Cycle
end BabaiDiameter.LogLog.Quantum
