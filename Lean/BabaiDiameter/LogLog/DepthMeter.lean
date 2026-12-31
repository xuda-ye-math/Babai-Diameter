import BabaiDiameter.LogLog.DepthData
import BabaiDiameter.LogLog.QuantumLetters
import BabaiDiameter.LogLog.QuantumChainEntropy
import BabaiDiameter.Models.Action

/-! A conjugation-invariant matrix weight on an exact representation.
We measure the squared displacement of that weight. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Matrix Real Quantum
open scoped ComplexOrder MatrixOrder commutatorElement

structure Meter (G : Type) [Group G] where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  [ne : Nonempty I]
  U : UnitaryAction G I
  B : Matrix I I ℂ
  norm : B.frobeniusNorm^2 = 1
  fixed : ∀ x, B * U.rep x = U.rep x * B

attribute [instance] Meter.ft Meter.dec Meter.ne

namespace Meter
variable {G : Type} [Group G] (a : Meter G)

def cost (x : G) := ((a.U.rep x - 1) * a.B).frobeniusNorm^2

def dim : ℕ := Fintype.card a.I

end Meter
end BabaiDiameter.LogLog.Depth
