import BabaiDiameter.Classes.Center

/-! A second moment identity for products with one irreducible matrix. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

omit [DecidableEq I] in
theorem trace_square (A : Matrix I I ℂ) :
    (Aᴴ*A).trace = (A.frobeniusNorm^2:ℝ) :=
  trace_conjTranspose_mul_self_eq_frobeniusNorm_sq A

omit [DecidableEq I] in
theorem trace_product (A B U : Matrix I I ℂ) :
    ((A*U*B)ᴴ*(A*U*B)).trace = ((Aᴴ*A)*(U*(B*Bᴴ)*Uᴴ)).trace := by
  rw [trace_mul_comm,conjTranspose_mul,conjTranspose_mul]
  calc
    _ = (A*(U*(B*Bᴴ)*Uᴴ)*Aᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := trace_mul_cycle _ _ _

theorem moment [Fintype G] (irr : ρ.IsIrreducible) (A B : Matrix I I ℂ) :
    (∑ g : G, (A*ρ g*B).frobeniusNorm^2) =
      Fintype.card G * (A.frobeniusNorm^2*B.frobeniusNorm^2) / Fintype.card I := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← trace_square,trace_product]
  rw [← trace_sum,← Matrix.mul_sum,irr.sum_conj,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_mul_comm B,trace_square,
    trace_square,smul_eq_mul]
  push_cast
  ring

theorem moment_inv [Fintype G] (irr : ρ.IsIrreducible) (A B : Matrix I I ℂ) :
    (∑ g : G, (A*ρ g⁻¹*B).frobeniusNorm^2) =
      Fintype.card G * (A.frobeniusNorm^2*B.frobeniusNorm^2) / Fintype.card I :=
  (Equiv.sum_comp (Equiv.inv G) (fun g => (A*ρ g*B).frobeniusNorm^2)).trans (moment irr A B)

end BabaiDiameter.Classes
