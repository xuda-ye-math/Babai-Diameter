import BabaiDiameter.Averaging.Choice

/-! The averaged positive contraction and its law of differences. -/
set_option autoImplicit false
namespace BabaiDiameter.Averaging
open Matrix HS Conjugacy Moments
variable {G I J : Type*} [Fintype I] [Fintype J]
  (ρ : Law (Law G)) (M : G → Matrix I I ℂ) (A B : Matrix I J ℂ)

noncomputable def square (M : G → Matrix I I ℂ) (μ : Law G) :=
  (avg μ M)ᴴ * avg μ M

noncomputable def op (ρ : Law (Law G)) (M : G → Matrix I I ℂ) :=
  avg ρ (square M)

noncomputable def differences [Group G] (ρ : Law (Law G)) := ρ.bind diffLaw

theorem adj : (op ρ M)ᴴ = op ρ M := by
  rw [op,avg_adj]
  congr 1
  funext μ
  rw [square,conjTranspose_mul,conjTranspose_conjTranspose]

theorem self_adj : dot (op ρ M * A) B = dot A (op ρ M * B) := by
  rw [dot_adj,adj]

theorem value : dot A (op ρ M*A) = ρ.ex (fun μ => (avg μ M*A).frobeniusNorm^2) := by
  rw [op,avg_mul,dot_avg]
  refine ρ.ex_congr fun μ => ?_
  rw [square,Matrix.mul_assoc,← dot_adj,dot_self]

theorem positive : 0 ≤ dot A (op ρ M*A) := by
  rw [value]
  exact ρ.ex_nonneg _ (fun _ => sq_nonneg _)

theorem cross :
    ‖pair (op ρ M*A) B‖ ≤ (dot A (op ρ M*A)+dot B (op ρ M*B))/2 := by
  rw [value,value,← Law.ex_add,← Law.ex_div_const]
  have eq : pair (op ρ M*A) B = cx ρ (fun μ => pair (avg μ M*A) (avg μ M*B)) := by
    have one (μ : Law G) : pair (square M μ*A) B = pair (avg μ M*A) (avg μ M*B) := by
      rw [square,Matrix.mul_assoc,pair_adj,conjTranspose_conjTranspose]
    simp only [← one]
    rw [op,avg_mul]
    simp only [pair,avg,conjTranspose_sum,conjTranspose_smul,star_trivial,
      Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.real_smul,cx]
  rw [eq]
  apply le_trans (cx_norm _ _)
  refine ρ.ex_mono fun μ => (pair_le _ _).trans ?_
  linarith only [sq_nonneg ((avg μ M*A).frobeniusNorm-(avg μ M*B).frobeniusNorm)]

theorem gap : (op ρ M*A).frobeniusNorm^2 - dot (op ρ M*A) (op ρ M*(op ρ M*A)) ≤
    dot A (op ρ M*A) - (op ρ M*A).frobeniusNorm^2 := by
  have p := positive ρ M (A-op ρ M*A)
  rw [Matrix.mul_sub,sub_dot,dot_sub,dot_sub,← self_adj ρ M A (op ρ M*A),dot_self] at p
  linarith only [p]

end BabaiDiameter.Averaging
