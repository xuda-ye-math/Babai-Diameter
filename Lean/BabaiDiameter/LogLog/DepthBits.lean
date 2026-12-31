import BabaiDiameter.LogLog.DepthData

/-! Addresses in a full binary commutator tree. The first bit selects
the first argument or the second argument of the outer commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open scoped commutatorElement

abbrev Bits (n : ℕ) := Fin n → Bool

def distance {n : ℕ} (w z : Bits n) := (Finset.univ.filter fun i => w i ≠ z i).card

def tree {G : Type} [Group G] : {n : ℕ} → (Bits n → G) → G
  | 0, f => f Fin.elim0
  | n+1, f => ⁅tree (n:=n) (fun w => f (Fin.cons false w)),
                tree (n:=n) (fun w => f (Fin.cons true w))⁆

end BabaiDiameter.LogLog.Depth
