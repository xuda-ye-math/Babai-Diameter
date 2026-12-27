import BabaiDiameter.Spectral.Cut
import BabaiDiameter.Smoothing.Average

/-! A gap on one side controls the commutator and the comparison of two
spectral projections. The latter requires no eigenvalue matching. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real
variable {I : Type*} [Fintype I] {A B U V : Matrix I I ℂ} {δ t : ℝ}

theorem frob_compare (dp : 0 ≤ δ) (le : ∀ i j, δ * ‖A i j‖ ≤ ‖B i j‖) :
    δ * A.frobeniusNorm ≤ B.frobeniusNorm := by
  apply le_of_sq_le_sq _ (frobeniusNorm_nonneg _)
  rw [mul_pow,frobeniusNorm_sq,frobeniusNorm_sq]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le i j) 2

variable [DecidableEq I] {d e : I → ℝ}

theorem change_basis_frob (u : A.IsDiagonalization U d) (v : B.IsDiagonalization V e)
    (M : Matrix I I ℂ) : (Uᴴ * M * V).frobeniusNorm = M.frobeniusNorm := by
  have id : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,u.mul_conjTranspose_self]
  rw [frobeniusNorm_mul_coisometry _ v.mul_conjTranspose_self,frobeniusNorm_isometry_mul id]

theorem mixed_entry (u : A.IsDiagonalization U d) (v : B.IsDiagonalization V e)
    (M : Matrix I I ℂ) (i j : I) :
    ‖(Uᴴ * (A*M - M*B) * V) i j‖ = |d i - e j| * ‖(Uᴴ * M * V) i j‖ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Uᴴ A,u.conjTranspose_mul_eq,
    Matrix.mul_assoc Uᴴ (M*B),Matrix.mul_assoc M B V,v.mul_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M V,← Matrix.mul_assoc Uᴴ (M * V),Matrix.sub_apply,diagonal_mul,mul_diagonal]
  let b := (Uᴴ * (M * V)) i j
  change ‖(d i:ℂ) * b - b * (e j:ℂ)‖ = |d i - e j| * ‖b‖
  rw [mul_comm _ ((e j):ℂ),← _root_.sub_mul,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem cut_intertwiner (p : A.IsHermitian) (q : B.IsHermitian)
    (dp : 0 ≤ δ) (gap : ∀ i, δ ≤ |p.eigenvalues i - t|) (M : Matrix I I ℂ) :
    δ * (spectralCut A t * M - M * spectralCut B t).frobeniusNorm ≤
      (A*M - M*B).frobeniusNorm := by
  have u := p.isDiagonalization
  have v := q.isDiagonalization
  rw [← change_basis_frob u v (spectralCut A t * M - M * spectralCut B t),
    ← change_basis_frob u v (A*M-M*B)]
  apply frob_compare dp
  intro i j
  rw [spectralCut,spectralCut,mixed_entry (u.cfc _) (v.cfc _),mixed_entry u v,← _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_right (above_lipschitz (gap i)) (norm_nonneg _)

theorem cut_distance (p : A.IsHermitian) (q : B.IsHermitian)
    (dp : 0 ≤ δ) (gap : ∀ i, δ ≤ |p.eigenvalues i - t|) :
    δ * (spectralCut A t - spectralCut B t).frobeniusNorm ≤ (A-B).frobeniusNorm := by
  simpa only [Matrix.mul_one,Matrix.one_mul] using cut_intertwiner p q dp gap 1

theorem UnitaryAction.speed_cut {G : Type*} [Group G] (U : UnitaryAction G I)
    (p : A.IsHermitian) (dp : 0 ≤ δ) (gap : ∀ i, δ ≤ |p.eigenvalues i - t|) (g : G) :
    δ * U.speed (spectralCut A t) g ≤ U.speed A g := by
  rw [U.speed_comm,U.speed_comm,frobeniusNorm_sub_comm,frobeniusNorm_sub_comm (U.rep g * A)]
  exact cut_intertwiner p p dp gap _

theorem UnitaryAction.energy_cut {G : Type*} [Group G] (U : UnitaryAction G I)
    (p : A.IsHermitian) (dp : 0 ≤ δ) (gap : ∀ i, δ ≤ |p.eigenvalues i - t|) (μ : Law G) :
    δ^2 * U.actionEnergy μ (spectralCut A t) ≤ U.actionEnergy μ A := by
  rw [UnitaryAction.actionEnergy,UnitaryAction.actionEnergy,← Law.ex_const_mul]
  exact μ.ex_mono fun x => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg dp (U.speed_nonneg _ _)) (U.speed_cut p dp gap x) _

end BabaiDiameter
