import BabaiDiameter.LogLog.QuantumChoi

/-! The complementary marginals of a vector have the same nonzero
spectrum. No choice of basis is shared between the two registers. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def leftMarginal (Ω : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ k, Ω (i,k) (j,k)

def rightMarginal (Ω : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => ∑ k, Ω (k,i) (k,j)

end BabaiDiameter.LogLog.Quantum
