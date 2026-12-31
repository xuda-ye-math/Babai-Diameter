import BabaiDiameter.LogLog.QuantumLetters

/-! The mean of the overlaps is exactly the identity on diagonal blocks.
For the other blocks its second moment is bounded by the pairwise
coefficient estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype κ]

private theorem diagonal_sum {f : κ → κ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (diag : ∀ a, f a a ≤ 1) (off : ∀ b a, a ≠ b → f b a ≤ r) :
    ∑ b, ∑ a, f b a ≤ (Fintype.card κ:ℝ) * (1 + Fintype.card κ * r) := by
  classical
  have row (b : κ) : ∑ a, f b a ≤ 1 + (Fintype.card κ:ℝ) * r := by
    calc
      _ ≤ ∑ a : κ, ((if b = a then 1 else 0) + r) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases p : b = a
        · subst a
          rw [ite_eq_left rfl]
          exact (diag b).trans (le_add_of_nonneg_right hr)
        · rw [ite_eq_right p,zero_add]
          exact off b a (Ne.symm p)
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (Finset.sum_le_sum fun b _ => row b).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [Fintype ι]

def Wavg (X Y : κ → Matrix ι ι ℂ) (b a : κ) : Matrix (ι × ι) (ι × ι) ℂ :=
  (Fintype.card κ:ℝ)⁻¹ • ∑ e, W X Y e b a

theorem Wavg_square (X Y : κ → Matrix ι ι ℂ) (σ : Matrix (ι × ι) (ι × ι) ℂ) (b a : κ) :
    (σ * ((Wavg X Y b a)ᴴ * Wavg X Y b a)).trace.re =
      ((Fintype.card κ:ℝ)⁻¹)^2 *
        ∑ e, ∑ f, (σ * (W X Y e b a)ᴴ * W X Y f b a).trace.re := by
  rw [Wavg,conjTranspose_smul,star_trivial,conjTranspose_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,Matrix.mul_smul,trace_smul,trace_smul,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  simp only [Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]

variable [DecidableEq ι] [Nonempty κ] {X Y : κ → Matrix ι ι ℂ}
  {σ : Matrix (ι × ι) (ι × ι) ℂ}
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ) (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ)
  (hs : State σ)
  (coeff : ∀ a b e f, a ≠ b → e ≠ f →
    ‖(σ * (W X Y e b a)ᴴ * W X Y f b a).trace‖ ≤ 1 / (Fintype.card κ:ℝ))
include ux uy

theorem Wavg_diag (a : κ) : Wavg X Y a a = 1 := by
  rw [Wavg,Finset.smul_sum]
  simp only [W_diag ux uy,uniform_scale]

include hs coeff

theorem Wavg_off (b a : κ) (ne : a ≠ b) :
    (σ * ((Wavg X Y b a)ᴴ * Wavg X Y b a)).trace.re ≤ 2 / (Fintype.card κ:ℝ) := by
  have k : (0:ℝ) < Fintype.card κ := by positivity
  have diag (e : κ) : (σ * (W X Y e b a)ᴴ * W X Y e b a).trace.re ≤ 1 := by
    rw [Matrix.mul_assoc,show (W X Y e b a)ᴴ * W X Y e b a = 1 from
      mem_unitaryGroup_iff'.mp (W_unit ux uy e b a),Matrix.mul_one,hs.re]
  rw [Wavg_square]
  apply (mul_le_mul_of_nonneg_left (diagonal_sum (r:=1/(Fintype.card κ:ℝ)) (by positivity)
    diag (fun e f h => (Complex.re_le_norm _).trans (coeff a b e f ne (Ne.symm h))))
      (sq_nonneg _)).trans_eq
  field_simp
  ring

theorem overlap_bound :
    ∑ b, ∑ a, (σ * ((Wavg X Y b a)ᴴ * Wavg X Y b a)).trace.re ≤
      3 * (Fintype.card κ:ℝ) := by
  have k : (0:ℝ) < Fintype.card κ := by positivity
  apply (diagonal_sum (by positivity) _ (Wavg_off ux uy hs coeff)).trans_eq
  · field_simp
    ring
  · intro a
    rw [Wavg_diag ux uy,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hs.re]

end BabaiDiameter.LogLog.Quantum
