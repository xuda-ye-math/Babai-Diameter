import BabaiDiameter.Tensor.Words

/-! A binomial rank bound for entrywise powers of factored matrices. -/
set_option autoImplicit false
namespace BabaiDiameter.Tensor
open Matrix Finset Real
open scoped ComplexConjugate Classical
variable {I J : Type*} [Fintype I] [Fintype J] {n d : ℕ} {z t Y : ℝ} {K : Matrix J J ℂ}

def power (K : Matrix J J ℂ) (n : ℕ) : Matrix J J ℂ := of fun x y => K x y ^ n

theorem rank {a b : J → I → ℂ} (e : ∀ x y, K x y = ∑ i, a x i * b y i) (n : ℕ) :
    (power K n).rank ≤ (Fintype.card I + n - 1).choose n := by
  choose g h using fun y => expansion (b y) n
  let A : Matrix J (Sym I n) ℂ := of fun x s => monomial (a x) s
  let B : Matrix (Sym I n) J ℂ := of fun s y => g y s
  have eq : power K n = A*B := by
    ext x y
    change K x y ^ n = _
    rw [e]
    exact h y (a x)
  rw [eq,← Sym.card_sym_eq_choose (α:=I)]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

omit [Fintype J] in
theorem hermitian (h : K.IsHermitian) (n : ℕ) : (power K n).IsHermitian := by
  ext i j
  simp only [power,conjTranspose_apply,of_apply,star_pow,h.apply]

end BabaiDiameter.Tensor
