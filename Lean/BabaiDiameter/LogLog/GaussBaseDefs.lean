import Mathlib.Probability.Distributions.Gaussian.Multivariate
import BabaiDiameter.LogLog.BridgeActive
import BabaiDiameter.LogLog.CycleLog

/-! The complex Gaussian obtained from the standard Gaussian on the underlying real space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev E (I : Type) [Fintype I] := EuclideanSpace ℂ I

def applyM (A : Matrix I I ℂ) (z : E I) := A.toEuclideanLin z

def law (A : Matrix I I ℂ) := (stdGaussian (E I)).map (applyM (CFC.sqrt A))

def ll (A : Matrix I I ℂ) (z : E I) :=
  ⟪z, applyM (1-A⁻¹) z⟫_ℝ / 2 - Real.log A.det.re

end BabaiDiameter.LogLog.Gauss
