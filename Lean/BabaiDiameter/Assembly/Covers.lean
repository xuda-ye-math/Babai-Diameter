import BabaiDiameter.Assembly.Realized
import BabaiDiameter.LowDegree.Cover
import BabaiDiameter.Records.Automorphisms
import BabaiDiameter.Summands.Internal
import BabaiDiameter.Summands.Correction
import BabaiDiameter.Sharing.Columns
import BabaiDiameter.Detection.Subproduct
import BabaiDiameter.Detection.Subgroup
import BabaiDiameter.Partitions.Three
import BabaiDiameter.Partitions.Ordinary
import BabaiDiameter.Classification.Equivalence

/-! A disjunction of matrix cover conditions, with allowance for a finite number of exceptional orders. -/
set_option autoImplicit false
namespace BabaiDiameter.Assembly
open Natural TauCeti
open Real (log)
universe u

def Covered (G : Type u) [Group G] [Fintype G] : Prop := Realized G ∨ LowDegree.Bounded G

theorem Covered.transfer {G G' : Type*} [Group G] [Fintype G] [Group G'] [Fintype G']
    (e : G ≃* G') : Covered G → Covered G' :=
  Or.imp (Realized.transfer e) (LowDegree.Bounded.transfer e)

end BabaiDiameter.Assembly
