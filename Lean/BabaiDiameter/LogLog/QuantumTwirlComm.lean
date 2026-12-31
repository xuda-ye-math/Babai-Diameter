import BabaiDiameter.LogLog.QuantumTranslation

/-! Approximate left invariance of a law gives a commutator estimate
uniform over all positive contractive tests. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ Z : Type*} [Fintype ι] [Fintype Z]
  {μ ν : Law Z} {δ ε : ℝ}

theorem avg_law_distance {F : Z → Matrix ι ι ℂ} (op : ∀ z, (F z).opNorm ≤ 1)
    (dist : statDist μ ν ≤ δ) :
    (avg μ F - avg ν F).opNorm ≤ 2 * δ := by
  rw [statDist_eq_half_sum] at dist
  simp only [avg,← Finset.sum_sub_distrib,← sub_smul]
  apply (opNorm_sum_le _ _).trans
  apply le_trans _ (show ∑ z, |μ.mass z - ν.mass z| ≤ 2*δ from by linarith)
  exact Finset.sum_le_sum fun z _ => by
    rw [opNorm_real_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) (op z)

theorem avg_op_distance {F G : Z → Matrix ι ι ℂ}
    (bound : ∀ z ∈ μ.support, (F z - G z).opNorm ≤ δ) :
    (avg μ F - avg μ G).opNorm ≤ δ := by
  rw [← mean_avg,← mean_avg]
  simp only [mean,← Finset.sum_sub_distrib,← smul_sub]
  exact opNorm_sum_smul_le (fun z _ => μ.mass_nonneg z) μ.sum_support_mass bound

omit [Fintype ι] in
theorem avg_map (μ : Law Z) (f : Z → Z) (F : Z → Matrix ι ι ℂ) :
    avg (μ.map f) F = avg μ (fun z => F (f z)) := by
  rw [← mean_avg,mean_map,mean_avg]

variable [DecidableEq ι]

theorem op_conj_difference {U V Q : Matrix ι ι ℂ}
    (hu : U ∈ unitaryGroup ι ℂ) (hv : V ∈ unitaryGroup ι ℂ)
    (hq : Q.opNorm ≤ 1) (near : (U - V).opNorm ≤ ε) :
    (U * Q * Uᴴ - V * Q * Vᴴ).opNorm ≤ 2*ε := by
  apply (opNorm_mul_sub_mul_le (opNorm_mul_le_one (opNorm_le_one_of_unitary hv) hq)
    (by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_unitary hu)).trans
  rw [← Matrix.sub_mul,← conjTranspose_sub,opNorm_conjTranspose,two_mul]
  exact add_le_add ((opNorm_mul_le_left _ hq).trans near) near

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem hat_mul (U V : Matrix ι ι ℂ) :
    hat (κ:=κ) (U * V) = hat U * hat V := by
  rw [hat,hat,hat,← mul_kronecker_mul,Matrix.one_mul]

theorem twirl_comm {U : Matrix ι ι ℂ} {A : Z → Matrix ι ι ℂ}
    {f : Z → Z} {Q : Matrix (κ × ι) (κ × ι) ℂ}
    (hu : U ∈ unitaryGroup ι ℂ) (unit : ∀ z, A z ∈ unitaryGroup ι ℂ)
    (dist : statDist (μ.map f) μ ≤ δ)
    (near : ∀ z ∈ μ.support, (A (f z) - U * A z).opNorm ≤ ε)
    (p : 0 ≤ Q) (b : Q ≤ 1) :
    (twirl μ A Q * hat U - hat U * twirl μ A Q).opNorm ≤ 2*ε + 2*δ := by
  let D := hat (κ:=κ) U
  let F (z : Z) := hat (A z) * Q * (hat (A z))ᴴ
  have ud : D ∈ unitaryGroup (κ × ι) ℂ := hat_unitary hu
  have q := (nonneg_iff_posSemidef.mp p).opNorm_le_one (Matrix.le_iff.mp b)
  have op (z : Z) : (F z).opNorm ≤ 1 := by
    have h := hat_unitary (κ:=κ) (unit z)
    rw [show F z = _ from rfl,opNorm_mul_unitary _
      (show (hat (κ:=κ) (A z))ᴴ ∈ unitaryGroup (κ × ι) ℂ from Unitary.star_mem h),
      opNorm_unitary_mul h]
    exact q
  have localBound (z : Z) (hz : z ∈ μ.support) :
      (D * F z * Dᴴ - F (f z)).opNorm ≤ 2*ε := by
    have t : D * F z * Dᴴ = hat (U * A z) * Q * (hat (U * A z))ᴴ := by
      unfold D F
      rw [hat_mul,conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [t,opNorm_sub_comm]
    apply op_conj_difference (hat_unitary (unit (f z)))
      (hat_unitary ((unitaryGroup ι ℂ).mul_mem hu (unit z))) q
    rw [← hat_sub]
    exact (hat_norm _).trans (near z hz)
  have eq : D * twirl μ A Q * Dᴴ = avg μ (fun z => D * F z * Dᴴ) := by
    simp only [twirl,avg,F,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have close : (D * twirl μ A Q * Dᴴ - avg (μ.map f) F).opNorm ≤ 2*ε := by
    rw [eq,avg_map]
    exact avg_op_distance localBound
  have t : D * Dᴴ = 1 := mem_unitaryGroup_iff.mp ud
  change (twirl μ A Q * D - D * twirl μ A Q).opNorm ≤ _
  rw [← opNorm_mul_unitary _ (show Dᴴ ∈ unitaryGroup (κ × ι) ℂ from Unitary.star_mem ud),
    Matrix.sub_mul,Matrix.mul_assoc _ D,t,Matrix.mul_one,opNorm_sub_comm]
  apply (opNorm_sub_le_add_sub _ (avg (μ.map f) F) _).trans
  exact add_le_add close (avg_law_distance op dist)

end BabaiDiameter.LogLog.Quantum
