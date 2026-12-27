import BabaiDiameter.Balance.Gram

/-! Control both orders of a product through a single Gram matrix. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix HS Finset
variable {I J : Type*} [Fintype I] [Fintype J] {D A : Matrix I I ℂ}

theorem swap_product (hd : Normal D) (ha : Normal A) :
    (D*A).frobeniusNorm^2 = (A*D).frobeniusNorm^2 := by
  rw [hs_norm_sq,hs_norm_sq,conjTranspose_mul,conjTranspose_mul,
    Matrix.mul_assoc Aᴴ Dᴴ,← Matrix.mul_assoc Dᴴ D,hd,
    trace_mul_comm Aᴴ,Matrix.mul_assoc,← ha]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm D]
  simp only [Matrix.mul_assoc]

theorem comm_square (hd : Normal D) (ha : Normal A) :
    (D*A-A*D).frobeniusNorm^2 ≤ 4*(A*D).frobeniusNorm^2 := by
  have le := pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_sub_le (D*A) (A*D)) 2
  linarith only [le,swap_product hd ha,sq_nonneg ((D*A).frobeniusNorm - (A*D).frobeniusNorm)]

theorem overlap (L : J → Matrix I I ℂ) (hn : ∀ j, Normal (L j)) (ha : Normal A) :
    ∑ i, (L i*A-A*L i).frobeniusNorm^2 ≤
      4 * (A.frobeniusNorm * (A*gram L).frobeniusNorm) := by
  apply (sum_le_sum (fun j _ => comm_square (hn j) ha)).trans
  rw [← Finset.mul_sum,gram_dot]
  exact mul_le_mul_of_nonneg_left (dot_le _ _) (by norm_num)

theorem witness {n : ℕ} {s : ℝ} (sp : 0 < s) (np : (0:ℝ) < n)
    (L : Fin n → Matrix I I ℂ) (hn : ∀ i, Normal (L i))
    (ha : Normal A) (size : A.frobeniusNorm ≤ 3*s)
    (bound : (A*gram L).frobeniusNorm ≤ n*s/10^45)
    (E : Finset (Fin n)) (many : (n:ℝ)/10^40 ≤ E.card) :
    ∃ i ∈ E, (L i*A-A*L i).frobeniusNorm ≤ s/4 := by
  by_contra! miss
  have lo := sum_le_sum (s := E) (fun i hi => pow_le_pow_left₀
    (by positivity : 0 ≤ s/4) (miss i hi).le 2)
  rw [sum_const,nsmul_eq_mul] at lo
  have hi := (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun i _ _ => sq_nonneg (L i*A-A*L i).frobeniusNorm)).trans (overlap L hn ha)
  have fin := (mul_le_mul_of_nonneg_right many (sq_nonneg (s/4))).trans (lo.trans
    (hi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul size bound (frobeniusNorm_nonneg _) (by positivity)) (by norm_num))))
  linarith only [fin,show 0 < (n:ℝ)*s^2 by positivity]

end BabaiDiameter.Balance
