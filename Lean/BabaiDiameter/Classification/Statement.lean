import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import BabaiDiameter.Basic

/-!
# The classification input

The hypothesis has exactly the type of the covering statement for the indexed
carriers used by AxiomMath at b78a4e29973b8eaa19bd9f951f597338d80ff356.
The proof of the classification is not imported.
-/

set_option autoImplicit false
namespace BabaiDiameter
universe u

/-- The classification proposition is the sole hypothesis of the diameter bound. -/
def Target : Prop :=
  TauCeti.ClassificationStatement.{0} → QuasipolynomialDiameter.{u}

/-- Types of arbitrary universes are allowed on the diameter side. -/
theorem classified (cfsg : TauCeti.ClassificationStatement.{0})
    (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] :
    ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group) :=
  TauCeti.classificationStatement_iff.mp cfsg.of_universe G

/-- Eliminate the cyclic branch before making any choices of concrete models. -/
theorem nonabelian_cases (cfsg : TauCeti.ClassificationStatement.{0})
    (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] (na : ¬ IsMulCommutative G) :
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))) ∨
    (∃ i : TauCeti.ValidLieTypeIndex, Nonempty (G ≃* i.Group)) ∨
    (∃ j : TauCeti.SporadicName, Nonempty (G ≃* j.Group)) := by
  obtain ⟨i, ⟨e⟩⟩ := classified cfsg G
  cases i with
  | cyclic p _ =>
    change G ≃* Multiplicative (ZMod p) at e
    exfalso
    apply na
    exact ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  | alternating n hn => exact .inl ⟨n, hn, ⟨e⟩⟩
  | lie i => exact .inr (.inl ⟨i, ⟨e⟩⟩)
  | sporadic j => exact .inr (.inr ⟨j, ⟨e⟩⟩)

end BabaiDiameter
