import BabaiDiameter.LogLog.DifferenceCutProjection

/-! In a diagonalizing basis, the squared modulus of one diagonal entry
is itself a diagonal entry with a rank-one state inserted. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Difference
variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
  {B V W θ : Matrix I I ℂ}

theorem coordinate (i : I) : State (single i i (1:ℂ)) := by
  have p := posSemidef_conjTranspose_mul_self (single i i (1:ℂ))
  rw [conjTranspose_single,star_one,single_mul_single_same,one_mul] at p
  exact ⟨p,trace_single_eq_same _ _⟩

theorem square (M : Matrix I I ℂ) (i : I) :
    ‖M i i‖^2 = ((Mᴴ * single i i (1:ℂ) * M) i i).re := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [mul_single_apply_same,mul_one,conjTranspose_apply,Complex.star_def,mul_comm,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  intro j _ ne
  rw [mul_single_apply_of_ne _ _ _ _ _ ne,zero_mul]

variable {Y : Type} [Fintype Y] (μ : Law Y) (X : Y → Matrix I I ℂ)

theorem rotated (ux : ∀ y ∈ μ.support, X y ∈ unitaryGroup I ℂ) {Q : Matrix I I ℂ}
    (st : State Q) : State (avg μ (fun a => (X a)ᴴ * Q * X a)) := by
  rw [← mean_avg]
  apply State.mean
  intro a ha
  have u : (X a)ᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem (ux a ha)
  simpa only [conjTranspose_conjTranspose] using st.conj u

theorem diagonal_square (star : B.IsHermitian) (V W : Matrix I I ℂ) (i : I) :
    μ.ex (fun a => ‖(Wᴴ * (Vᴴ * X a * B) * W) i i‖^2) =
      let Q := V*(W*single i i (1:ℂ)*Wᴴ)*Vᴴ
      let A := avg μ (fun a => (X a)ᴴ*Q*X a)
      ((Wᴴ*(B*A*B)*W) i i).re := by
  let Q := V*(W*single i i (1:ℂ)*Wᴴ)*Vᴴ
  let C := fun a => (X a)ᴴ*Q*X a
  have entry (a : Y) : ‖(Wᴴ * (Vᴴ * X a * B) * W) i i‖^2 =
      ((Wᴴ*(B*C a*B)*W) i i).re := by
    rw [square]
    simp only [C,Q,conjTranspose_mul,conjTranspose_conjTranspose,star.eq,Matrix.mul_assoc]
  apply (μ.ex_congr entry).trans
  rw [← mean_re μ (fun a => Wᴴ*(B*C a*B)*W) i i]
  change _ = ((Wᴴ*(B*avg μ C*B)*W) i i).re
  rw [← mean_avg]
  simp only [mean,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem column (star : B.IsHermitian) (uv : V ∈ unitaryGroup I ℂ)
    (uw : W ∈ unitaryGroup I ℂ)
    (bound : ∀ Q : Matrix I I ℂ, State Q →
      (B*avg μ (fun a => (X a)ᴴ*Q*X a)*B).opNorm ≤ 4/(r:ℝ)) (i : I) :
    μ.ex (fun a => ‖(Wᴴ * (Vᴴ * X a * B) * W) i i‖) ≤ 2/Real.sqrt (r:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (μ.ex_sq_le _).trans
  rw [diagonal_square μ X star V W i,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply (Complex.re_le_norm _).trans
  let Q := V*(W*single i i (1:ℂ)*Wᴴ)*Vᴴ
  let A := avg μ (fun a => (X a)ᴴ*Q*X a)
  apply (norm_apply_le_opNorm (Wᴴ*(B*A*B)*W) i i).trans
  rw [opNorm_mul_unitary _ uw,opNorm_unitary_mul
    (show Wᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem uw)]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  exact bound Q (((coordinate i).conj uw).conj uv)

omit [Fintype Y] in
theorem trace_average {d : I → ℝ} (st : State θ) (diag : θ.IsDiagonalization W d)
    {c : ℝ} (bound : ∀ i : I, μ.ex (fun a => ‖(Wᴴ * X a * W) i i‖) ≤ c) :
    μ.ex (fun a => ‖(θ*X a).trace‖) ≤ c := by
  have z := diag.posSemidef_iff.mp st.1
  have sum := diag.re_trace_eq
  rw [RCLike.re_to_complex,st.re] at sum
  let term (i : I) (a : Y) := d i * ‖(Wᴴ * X a * W) i i‖
  have est (a : Y) : ‖(θ*X a).trace‖ ≤ ∑ i, term i a := by
    rw [diag.eq,trace_mul_comm,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,trace]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change ‖(Wᴴ * X a * W * diagonal (fun j => (d j:ℂ))) i i‖ ≤ _
    rw [mul_diagonal,norm_mul,Complex.norm_of_nonneg (z i),mul_comm]
  apply (μ.ex_mono est).trans
  rw [μ.ex_sum Finset.univ term]
  apply le_trans _ (show ∑ i, d i*c ≤ c by rw [← Finset.sum_mul,← sum,one_mul])
  exact Finset.sum_le_sum fun i _ => by
    rw [show term i = fun a => d i * ‖(Wᴴ * X a * W) i i‖ from rfl,μ.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (bound i) (z i)

end Difference
end BabaiDiameter.LogLog.Quantum
