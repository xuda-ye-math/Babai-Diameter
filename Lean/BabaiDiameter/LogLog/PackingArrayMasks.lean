import BabaiDiameter.LogLog.PackingArrayBasis

/-! Compression of the square root to joint spectral blocks. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

open Quantum.Cluster
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {ρ X : Matrix I I ℂ} {b : I → J}

omit [Fintype J] in
theorem respects {A : Type} {p : A → I → ℂ}
    (same : ∀ i l, (∀ a, p a i = p a l) → b i = b l)
    (c : ∀ a, Commute X (diagonal (p a))) (j : J) : Commute X (mask b j) := by
  ext i l
  rw [mask,mul_diagonal,diagonal_mul]
  by_cases z : X i l = 0
  · simp [z]
  have h (a : A) : p a i = p a l := by
    have u := congrFun₂ (c a).eq i l
    rw [mul_diagonal,diagonal_mul,mul_comm (X i l)] at u
    exact (mul_right_cancel₀ z u).symm
  rw [same i l h,mul_comm]

theorem split (R : Matrix I I ℂ) (b : I → J) :
    (∑ j, (mask b j*R).frobeniusNorm^2) = R.frobeniusNorm^2 := by
  simp only [frobeniusNorm_sq,mask,diagonal_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single (b i)]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
  · simp

theorem diagonal_sq (st : State ρ) (f : I → ℂ) :
    (diagonal f*CFC.sqrt ρ).frobeniusNorm^2 = ∑ i, (ρ i i).re*‖f i‖^2 := by
  rw [Stationary.weighted_sq st,diagonal_conjTranspose,diagonal_mul_diagonal,
    trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,mul_diagonal]
  change (ρ i i*(star (f i) * f i)).re = _
  rw [Complex.star_def,mul_comm _ (f i),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem costs (st : State ρ) (p : I → ℂ) (b : I → J) (ζ : J → ℂ) :
    (∑ j, (diagonal p*(mask b j*CFC.sqrt ρ)-ζ j • (mask b j*CFC.sqrt ρ)).frobeniusNorm^2)
      = ∑ i, (ρ i i).re * ‖p i-ζ (b i)‖^2 := by
  let f := fun i => p i-ζ (b i)
  rw [← diagonal_sq st f,← split (diagonal f*CFC.sqrt ρ) b]
  refine sum_congr rfl fun j _ => ?_
  have eq : diagonal p*mask b j-ζ j • mask b j = mask b j * diagonal f := by
    rw [mask,diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_smul,diagonal_sub]
    ext i l
    by_cases hi : b i = j
    · subst j; simp [f,diagonal_apply]
    simp [hi,diagonal_apply]
  rw [← Matrix.mul_assoc,← Matrix.smul_mul,← Matrix.sub_mul,eq,Matrix.mul_assoc]

omit [Fintype J] in
def piece (ρ : Matrix I I ℂ) (b : I → J) (j : J) : Matrix I I ℂ :=
  mask b j*CFC.sqrt ρ*mask b j

omit [Fintype J] in
theorem piece_psd (ρ : Matrix I I ℂ) (b : I → J) (j : J) :
    (piece ρ b j).PosSemidef := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).mul_mul_conjTranspose_same
    (mask b j)
  rwa [(mask_proj b j).isHermitian.eq] at h

omit [Fintype J] in
theorem cut_right (X : Matrix I I ℂ) (b : I → J) (j : J) :
    (X*mask b j).frobeniusNorm^2 ≤ X.frobeniusNorm^2 :=
  pow_le_pow_left₀ (frobeniusNorm_nonneg _)
    ((frobeniusNorm_mul_le_mul_opNorm _ _).trans
      (mul_le_of_le_one_right (frobeniusNorm_nonneg _) (mask_proj b j).opNorm_le_one)) 2

theorem piece_sum (st : State ρ) (b : I → J) :
    ∑ j, (piece ρ b j).frobeniusNorm^2 ≤ 1 := by
  exact (sum_le_sum (s:=univ) (fun j _ => cut_right (mask b j*CFC.sqrt ρ) b j)).trans_eq
    ((split _ _).trans (Plateau.norm_sq st))

theorem crossing_cost (ρ : Matrix I I ℂ) (b : I → J) :
    (∑ j, (mask b j*CFC.sqrt ρ-piece ρ b j).frobeniusNorm^2) ≤
      2*off (CFC.sqrt ρ) b := by
  rw [← comm_sum]
  refine sum_le_sum fun j _ => pow_le_pow_left₀ (frobeniusNorm_nonneg _) ?_ 2
  have h := contract (mask_proj b j).opNorm_le_one
    (mask b j*CFC.sqrt ρ-CFC.sqrt ρ*mask b j)
  rwa [Matrix.mul_sub,← Matrix.mul_assoc,(mask_proj b j).mul_self,← Matrix.mul_assoc] at h

theorem move_cost (ρ : Matrix I I ℂ) (b : I → J) (comm : ∀ j, Commute X (mask b j)) :
    (∑ j, (X * piece ρ b j-piece ρ b j*X).frobeniusNorm^2)
      ≤ (CFC.sqrt ρ*X-X*CFC.sqrt ρ).frobeniusNorm^2 := by
  rw [frobeniusNorm_sub_comm,← split _ b]
  refine sum_le_sum fun j _ => ?_
  have eq : X*piece ρ b j-piece ρ b j*X =
      mask b j*(X*CFC.sqrt ρ-CFC.sqrt ρ*X)*mask b j := by
    unfold piece
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,← (comm j).eq]
    rw [← Matrix.mul_assoc X (mask b j), (comm j).eq,Matrix.mul_assoc]
  rw [eq]
  exact cut_right _ _ _

theorem piece_cost (ρ : Matrix I I ℂ) (b : I → J) (ζ : J → ℂ) (X : Matrix I I ℂ) :
    (∑ j, (X*piece ρ b j-ζ j • piece ρ b j).frobeniusNorm^2) ≤
      ∑ j, (X*(mask b j*CFC.sqrt ρ)-ζ j • (mask b j*CFC.sqrt ρ)).frobeniusNorm^2 := by
  refine sum_le_sum fun j _ => ?_
  rw [piece,← Matrix.mul_assoc,← Matrix.smul_mul,← Matrix.sub_mul]
  exact cut_right _ _ _

theorem leak_cost (ρ : Matrix I I ℂ) (b : I → J) (Q : J → Matrix I I ℂ) :
    (∑ j, ((1-Q j)*piece ρ b j).frobeniusNorm^2) ≤
      ∑ j, ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2 := by
  refine sum_le_sum fun j _ => ?_
  rw [piece,← Matrix.mul_assoc,← Matrix.mul_assoc _ _ (CFC.sqrt ρ)]
  exact cut_right _ _ _

end BabaiDiameter.LogLog.Packing.Spectral
