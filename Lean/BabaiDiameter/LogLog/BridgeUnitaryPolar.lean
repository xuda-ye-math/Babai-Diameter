import BabaiDiameter.LogLog.BridgeActive

/-! Polar factors measured in Frobenius norm, with an adjoint-preserving choice at involutions. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

namespace Compression
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem sqrt_near (h : A.PosSemidef) :
    (1-A.sqrt).frobeniusNorm ≤ (1-A).frobeniusNorm := by
  have one := h.1.isDiagonalization_cfc (fun _ => 1)
  rw [h.1.cfc_one] at one
  rw [←sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _),
    (one.sub h.isDiagonalization_sqrt).frobeniusNorm_sq,
    (one.sub h.1.isDiagonalization).frobeniusNorm_sq]
  apply Finset.sum_le_sum
  intro i _
  let t := √(h.1.eigenvalues i)
  change (1-t)^2 ≤ (1-h.1.eigenvalues i)^2
  have e : t^2 = h.1.eigenvalues i := sq_sqrt (h.eigenvalues_nonneg i)
  have p : 0 ≤ t := sqrt_nonneg _
  rw [←e,show 1-t^2 = (1-t)*(1+t) by ring,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right p))

theorem sign_factor (h : A.IsHermitian) :
    ∃ U : Matrix I I ℂ, U ∈ unitaryGroup I ℂ ∧ Uᴴ = U ∧
      A = U * (Aᴴ*A).sqrt := by
  let f := fun t : ℝ => if 0 ≤ t then (1:ℝ) else -1
  have unit : (fun t => f t*f t) = (fun _ => 1) := by
    funext t
    unfold f
    split <;> norm_num
  have id : (fun t => f t*|t|) = (fun t => t) := by
    funext t
    unfold f
    split
    · rename_i ht
      rw [abs_of_nonneg ht,one_mul]
    · rename_i ht
      rw [abs_of_neg (lt_of_not_ge ht),neg_one_mul,neg_neg]
  have sa := (isHermitian_cfc A f).eq
  refine ⟨cfc f A,mem_unitaryGroup_iff'.mpr ?_,sa,?_⟩
  · rw [star_eq_conjTranspose,sa,←h.cfc_mul,unit,h.cfc_one]
  · rw [h.eq,h.sqrt_mul_self_eq_cfc_abs,←h.cfc_mul,id,h.cfc_id]

theorem polar_bound {U : Matrix I I ℂ} (unit : U ∈ unitaryGroup I ℂ)
    (fact : A = U * (Aᴴ*A).sqrt) :
    (U-A).frobeniusNorm ≤ (1-Aᴴ*A).frobeniusNorm := by
  rw [show U-A = U*(1-(Aᴴ*A).sqrt) by rw [Matrix.mul_sub,Matrix.mul_one,←fact],
    frobeniusNorm_isometry_mul (mem_unitaryGroup_iff'.mp unit)]
  exact sqrt_near (posSemidef_conjTranspose_mul_self _)

end Compression

end BabaiDiameter.LogLog.Bridge.Active
