import BabaiDiameter.Balance.Descent

/-! Normal deviations of unitaries and their Gram matrices. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix HS Finset
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] {D A : Matrix I I ℂ}

def Normal (D : Matrix I I ℂ) : Prop := Dᴴ * D = D * Dᴴ

noncomputable def gram (L : J → Matrix I I ℂ) := ∑ i, L i * (L i)ᴴ

theorem gram_pos (L : J → Matrix I I ℂ) : (gram L).PosSemidef :=
  posSemidef_sum _ (fun _ _ => posSemidef_self_mul_conjTranspose _)

theorem gram_trace (L : J → Matrix I I ℂ) :
    (gram L).trace.re = ∑ i, (L i).frobeniusNorm^2 := by
  rw [gram,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mul_comm,hs_norm_sq]

theorem gram_bound {n : ℕ} {s : ℝ} (L : Fin n → Matrix I I ℂ)
    (size : ∀ i, (L i).frobeniusNorm = s) (op : ∀ i, (L i).opNorm ≤ 2) :
    (gram L).frobeniusNorm ≤ 2*n*s := by
  apply sum_bound
  intro i
  apply (frobeniusNorm_mul_le_opNorm_mul _ _).trans
  rw [frobeniusNorm_conjTranspose]
  exact (mul_le_mul_of_nonneg_right (op i) (frobeniusNorm_nonneg _)).trans_eq (by rw [size])

theorem gram_dot (L : J → Matrix I I ℂ) (A : Matrix I I ℂ) :
    ∑ i, (A * L i).frobeniusNorm^2 = dot A (A * gram L) := by
  rw [gram,Matrix.mul_sum,dot_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [hs_norm_sq,dot,pair,conjTranspose_mul,Matrix.mul_assoc]
  rw [trace_mul_comm (L i)ᴴ,Matrix.mul_assoc,Matrix.mul_assoc]

variable [DecidableEq I] {U W : Matrix I I ℂ}

theorem deviation (h : W ∈ unitaryGroup I ℂ) : Normal (W-1) := by
  simp only [Normal,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    show Wᴴ*W = 1 from h.1,show W*Wᴴ = 1 from h.2,Matrix.one_mul,Matrix.mul_one]
  abel

theorem deviation_op (h : W ∈ unitaryGroup I ℂ) : (W-1).opNorm ≤ 2 := by
  have le := opNorm_sub_le W (1 : Matrix I I ℂ)
  linarith only [le,opNorm_le_one_of_unitary h,opNorm_one_le (n := I) (𝕜 := ℂ)]

theorem rotate_normal (h : U ∈ unitaryGroup I ℂ) (no : Normal D) :
    Normal (rot U D) := by
  simp only [Normal,rot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,show Uᴴ*U = 1 from h.1,Matrix.one_mul,
    ← Matrix.mul_assoc Uᴴ U,show Uᴴ*U = 1 from h.1,Matrix.one_mul,
    ← Matrix.mul_assoc Dᴴ D,no,Matrix.mul_assoc D Dᴴ]

theorem rotate_square (h : U ∈ unitaryGroup I ℂ) (D : Matrix I I ℂ) :
    rot U D * (rot U D)ᴴ = rot U (D*Dᴴ) := by
  simp only [rot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,show Uᴴ*U = 1 from h.1,Matrix.one_mul]

theorem rot_op (h : U ∈ unitaryGroup I ℂ) (D : Matrix I I ℂ) :
    (rot U D).opNorm ≤ D.opNorm := by
  rw [rot,opNorm_mul_unitary _ (adj h)]
  exact opNorm_mul_le_right (opNorm_le_one_of_unitary h) _

end BabaiDiameter.Balance
