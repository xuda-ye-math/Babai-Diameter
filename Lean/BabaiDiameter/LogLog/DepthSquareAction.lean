import BabaiDiameter.LogLog.DepthMeter

/-! The conjugation representation on the full matrix space. Flattening a
matrix without dimension normalization preserves its Frobenius norm. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth.Square
open Real Matrix Quantum
open scoped ComplexOrder MatrixOrder Kronecker commutatorElement

variable {I : Type} [Fintype I]

def flat (A : Matrix I I ℂ) (i : I × I) := A i.1 i.2

theorem flat_trace (A : Matrix I I ℂ) :
    (vecMulVec (flat A) (star (flat A))).trace.re = A.frobeniusNorm^2 := by
  rw [trace_vecMulVec,dotProduct,Fintype.sum_prod_type,frobeniusNorm_sq]
  simp only [Complex.re_sum,Pi.star_apply,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq,flat]

theorem sharp_flat (U V : Matrix I I ℂ) :
    sharp U *ᵥ flat V = flat (U*V*Uᴴ) := by
  funext ⟨i,j⟩
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [sharp,flat,Matrix.mul_apply,Matrix.row_apply,kronecker_apply,transpose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable [DecidableEq I]

theorem unit_left {U : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    (U * A).frobeniusNorm^2 = A.frobeniusNorm^2 := by
  have id : Uᴴ*U = 1 := u.1
  rw [frobeniusNorm_sq_eq_re_trace,frobeniusNorm_sq_eq_re_trace,conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,id,Matrix.one_mul]

theorem unit_right {U : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    (A * U).frobeniusNorm^2 = A.frobeniusNorm^2 := by
  rw [← frobeniusNorm_conjTranspose (A*U),conjTranspose_mul,unit_left (U:=Uᴴ)
    (Unitary.star_mem u),frobeniusNorm_conjTranspose]

variable {G : Type} [Group G] (a : Meter G)

def action : UnitaryAction G (a.I × a.I) where
  rep := {
    toFun := fun x => sharp (a.U.rep x)
    map_one' := by
      rw [map_one,sharp,conjTranspose_one,transpose_one,one_kronecker_one]
    map_mul' := fun x y => by rw [map_mul,sharp_mul] }
  unitary := fun x => sharp_unitary (a.U.unitary x)

def orbit (z : G) := a.U.rep z * a.B

theorem orbit_norm (z : G) : (orbit a z).frobeniusNorm^2 = 1 :=
  (unit_left (a.U.unitary z) _).trans a.norm

theorem conjugate (x z : G) :
    (action a).rep x *ᵥ flat (orbit a z) = flat (orbit a (x*z*x⁻¹)) := by
  have id : a.U.rep x * (a.U.rep x)ᴴ = 1 := (a.U.unitary x).2
  have adj : (a.U.rep x)ᴴ = a.U.rep x⁻¹ := calc
    _ = a.U.rep x⁻¹ * a.U.rep x * (a.U.rep x)ᴴ := by
      rw [← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,id,Matrix.mul_one]
  change sharp (a.U.rep x) *ᵥ _ = _
  rw [sharp_flat,adj,orbit,orbit,map_mul,map_mul]
  simp only [Matrix.mul_assoc,a.fixed]

theorem comm_norm (x z : G) :
    (orbit a (x*z*x⁻¹) - orbit a z).frobeniusNorm^2 = a.cost ⁅x,z⁆ := by
  rw [Meter.cost,← unit_right (a.U.unitary z) ((a.U.rep ⁅x,z⁆-1)*a.B),
    Matrix.mul_assoc,a.fixed,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
    ← map_mul,commutatorElement_def,inv_mul_cancel_right,Matrix.sub_mul]
  rfl

end BabaiDiameter.LogLog.Depth.Square
