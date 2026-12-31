import BabaiDiameter.LogLog.QuantumEnsembleData

/-! The channel error uses a three-letter word. The noncentral
coefficient uses a four-letter word in the same model ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

namespace EnsembleData
variable (d : EnsembleData V M P) {x u : G}
  (hx : x ∈ V.sets (3*P^100000)) (hu : u ∈ V.sets (P^600000))
include d hx hu

theorem conjugate_error :
    (M (x*u*x⁻¹) - M x * M u * (M x)ᴴ).opNorm ≤ 2*(1/P^(10^7:ℕ)) := by
  have bx := d.short hx
  have t := d.model.ball_error V (pow_nonneg d.base.pos.le 600000) [x,u,x⁻¹]
    (by simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true]; exact ⟨bx,hu,V.inv bx⟩)
    (d.base.domain (by norm_num; linarith only [hundred_le d.large]))
  rw [show ([x,u,x⁻¹].length-1:ℕ) = 2 from rfl] at t
  simpa only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,Matrix.mul_one,
    Nat.cast_ofNat,d.model.adjoint x (d.base.balls (by decide) bx),mul_assoc,Matrix.mul_assoc]
    using t

theorem four_error :
    u⁻¹*x*u*x⁻¹ ∈ V.sets (P^600001) ∧
      (M (u⁻¹*x*u*x⁻¹) - (M u)ᴴ * (M x * M u * (M x)ᴴ)).opNorm ≤ 3*(1/P^(10^7:ℕ)) := by
  have bx := d.short hx
  have p := pow_nonneg d.base.pos.le 600000
  have letters : ∀ a ∈ [u⁻¹,x,u,x⁻¹], a ∈ V.sets (P^600000) := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨V.inv hu,bx,hu,V.inv bx⟩
  have len : (([u⁻¹,x,u,x⁻¹].length):ℝ) ≤ P := by
    norm_num
    linarith only [hundred_le d.large]
  constructor
  · simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using
      d.base.domain len (V.product p _ letters)
  · have t := d.model.ball_error V p _ letters (d.base.domain len)
    rw [show ([u⁻¹,x,u,x⁻¹].length-1:ℕ) = 3 from rfl] at t
    simpa only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,Matrix.mul_one,
      Nat.cast_ofNat,d.model.adjoint x (d.base.balls (by decide) bx),
      d.model.adjoint u (d.base.balls (by decide) hu),mul_assoc,Matrix.mul_assoc] using t

variable [Nonempty ι]

theorem pure_shift :
    (sharp (M x) * pure (M u) * (sharp (M x))ᴴ - pure (M (x*u*x⁻¹))).traceNorm ≤
      2 * (2 * (1/P^(10^7:ℕ))) := by
  have ux := d.base.unit (by decide) (d.short hx)
  have uu := d.base.unit (by decide) hu
  have unit : M x * M u * (M x)ᴴ ∈ unitaryGroup ι ℂ :=
    (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem ux uu) (Unitary.star_mem ux)
  rw [pure_conjugate,traceNorm_sub_comm]
  exact (pure_distance (d.model.unitary _ (d.conjugate_mem hx hu)) unit).trans
    (mul_le_mul_of_nonneg_left (d.conjugate_error hx hu) (by norm_num))

theorem pure_small (comm : u*x = x*u) :
    (pure (M u) * (sharp (M x) - 1)ᴴ * (sharp (M x) - 1)).trace.re ≤ 1/P^1000000 := by
  have h := d.conjugate_error hx hu
  rw [← comm,mul_inv_cancel_right,opNorm_sub_comm] at h
  exact (pure_kernel (d.base.unit (by decide) (d.short hx)) _ h).trans d.kernel_error

theorem pure_separated (nc : u ∉ Subgroup.centralizer ({x} : Set G)) :
    ‖(pure (M u) * sharp (M x)).trace‖ ≤ 1 - 1/10^242 + 3 * (1/P^(10^7:ℕ)) := by
  have ne : u⁻¹*x*u*x⁻¹ ≠ 1 := by
    intro e
    apply nc
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change u*x = x*u
    calc
      _ = u * (u⁻¹*x*u*x⁻¹) * x := by rw [e]; group
      _ = _ := by group
  obtain ⟨dom,err⟩ := d.four_error hx hu
  exact pure_gap err (d.gap _ dom ne)

end EnsembleData
end BabaiDiameter.LogLog.Quantum
