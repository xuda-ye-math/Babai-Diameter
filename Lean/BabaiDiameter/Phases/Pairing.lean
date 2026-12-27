import BabaiDiameter.Phases.Rules
import BabaiDiameter.HS.Action

/-! Approximate eigenoperators for distinct phases are nearly orthogonal. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}
variable {χ : J → G → ℂˣ}

open HS

theorem unit_frob (u : A ∈ unitaryGroup I ℂ) :
    A.frobeniusNorm = Real.sqrt (Fintype.card I) := by
  simpa only [Matrix.mul_one,frobeniusNorm_one] using isometry u (1 : Matrix I I ℂ)

theorem right_cancel (u : U ∈ unitaryGroup I ℂ) (A B : Matrix I I ℂ) :
    pair (A*U) (B*U) = pair A B := by
  have t : U*Uᴴ = 1 := u.2
  rw [pair,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
    Matrix.mul_assoc,t,Matrix.mul_one]
  rfl

omit [DecidableEq I] in
theorem phase_pair (a b : ℂ) (A B : Matrix I I ℂ) :
    pair (a • A) (b • B) = (star a*b)*pair A B := by
  rw [pair,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,pair]

theorem phase_norm (v : ‖a‖ = 1) (b z : ℂ) :
    ‖z - (star a*b)*z‖ = ‖a-b‖ * ‖z‖ := by
  have t : a * star a = 1 := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,v]; norm_num
  have e : a * (z - (star a*b)*z) = (a-b)*z := by
    rw [mul_sub,← mul_assoc,← mul_assoc,t,one_mul,sub_mul]
  have m := congrArg norm e
  rwa [norm_mul,norm_mul,v,one_mul] at m

theorem pair_bound (p : A ∈ unitaryGroup I ℂ) (q : B ∈ unitaryGroup I ℂ)
    (u : U ∈ unitaryGroup I ℂ) (v : ‖a‖ = 1)
    (x : (A*U - a • (U*A)).opNorm ≤ δ) (y : (B*U - b • (U*B)).opNorm ≤ δ) :
    ‖a-b‖*‖pair A B‖ ≤ 2*δ*Fintype.card I := by
  have l := (frobeniusNorm_le_opNorm_mul_sqrt_card _).trans
    (mul_le_mul_of_nonneg_right x (Real.sqrt_nonneg _))
  have r := (frobeniusNorm_le_opNorm_mul_sqrt_card _).trans
    (mul_le_mul_of_nonneg_right y (Real.sqrt_nonneg _))
  have t := pair_delta (A:=A*U) (B:=B*U) (C:=a • (U*A)) (D:=b • (U*B))
  rw [right_cancel u,phase_pair,pair_cancel u,phase_norm v,
    unit_frob (mul_mem q u),frobeniusNorm_smul,v,one_mul,unit_frob (mul_mem u p)] at t
  have z := Real.sqrt_nonneg (Fintype.card I)
  apply (t.trans (add_le_add (mul_le_mul_of_nonneg_right l z) (mul_le_mul_of_nonneg_left r z))).trans
  linarith only [congrArg (fun x => δ*x) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)))]

end BabaiDiameter.Phases
