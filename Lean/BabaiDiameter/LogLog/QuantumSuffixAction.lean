import BabaiDiameter.LogLog.QuantumCoherentNorm

/-! Suffix action on the state with labels retained. The final estimate
allows the model unitary to be replaced by a nearby product. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {U Z : Matrix ι ι ℂ} {h v t : ℝ}

theorem conjugated_error (hu : U ∈ unitaryGroup ι ℂ) {X V : Matrix ι ι ℂ}
    (close : (U * (X * V * Xᴴ) * Uᴴ - X * (U * V * Uᴴ) * Xᴴ).opNorm ≤ h) :
    (Uᴴ * X * U * V * (Uᴴ * X * U)ᴴ - X * V * Xᴴ).opNorm ≤ h := by
  have cancel (M : Matrix ι ι ℂ) : Uᴴ * (U * M * Uᴴ) * U = M := by
    have e : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_assoc,e,Matrix.mul_one]
  rw [← opNorm_unitary_mul (show Uᴴ ∈ unitaryGroup ι ℂ from Unitary.star_mem hu),
    ← opNorm_mul_unitary _ hu,Matrix.mul_sub,Matrix.sub_mul,cancel,opNorm_sub_comm] at close
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using close

variable [Fintype κ] [DecidableEq κ]

theorem rotation_replace (hu : U ∈ unitaryGroup ι ℂ) (hz : Z ∈ unitaryGroup ι ℂ)
    {Ω : Matrix (κ × ι) (κ × ι) ℂ} (s : State Ω)
    (action : ((hat U)ᴴ * Ω * hat U - Ω).traceNorm ≤ h)
    (close : (U - Z).opNorm ≤ t) :
    ((hat Z)ᴴ * Ω * hat Z - Ω).traceNorm ≤ h + 2*t := by
  apply (traceNorm_sub_le_add_sub _ ((hat U)ᴴ * Ω * hat U) _).trans
  rw [add_comm]
  refine add_le_add action ?_
  apply (rotation_distance (hat_unitary hz) (hat_unitary hu) s).trans
  rw [opNorm_sub_comm,← hat_sub]
  exact mul_le_mul_of_nonneg_left ((hat_norm _).trans close) (by norm_num)

variable [Nonempty ι] [Nonempty κ]
  {X : κ → Matrix ι ι ℂ} {τ : Law (Matrix ι ι ℂ)}
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ)
  (supp : ∀ V ∈ τ.support, V ∈ unitaryGroup ι ℂ)
  (hu : U ∈ unitaryGroup ι ℂ)
  (close : ∀ a, ∀ V ∈ τ.support, (U * (X a * V * (X a)ᴴ) * Uᴴ -
    X a * (U * V * Uᴴ) * (X a)ᴴ).opNorm ≤ h)
  (near : (sharp U * choi τ * (sharp U)ᴴ - choi τ).traceNorm ≤ v)

include ux supp hu close near

theorem suffix_action :
    ((hat U)ᴴ * omegaState X (choi τ) * hat U - omegaState X (choi τ)).traceNorm ≤ 2*h + v := by
  let ρ := sharp U * choi τ * (sharp U)ᴴ
  have m := omega_letters_close (conjugated_unit ux hu) ux supp
    (fun a V hv => conjugated_error hu (close a V hv))
  rw [omega_covariance X _ hu] at m
  apply (traceNorm_sub_le_add_sub _ ((hat U)ᴴ * omegaState X ρ * hat U) _).trans
  rw [add_comm]
  refine add_le_add m ?_
  apply (distance_conj_adj (hat_unitary hu) _ _).trans
  apply (omega_distance ux _ _).trans
  rw [traceNorm_sub_comm]
  exact near

theorem suffix_action_replace (hz : Z ∈ unitaryGroup ι ℂ) (dist : (U - Z).opNorm ≤ t) :
    ((hat Z)ᴴ * omegaState X (choi τ) * hat Z - omegaState X (choi τ)).traceNorm ≤
      2*h + v + 2*t :=
  rotation_replace hu hz (omega_state ux supp) (suffix_action ux supp hu close near) dist

end BabaiDiameter.LogLog.Quantum
