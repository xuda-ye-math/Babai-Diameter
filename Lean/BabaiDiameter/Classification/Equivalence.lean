import BabaiDiameter.Classification.Reduction

/-! Noncommutativity is invariant under change of carrier. -/

set_option autoImplicit false
namespace BabaiDiameter
open Real
universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem noncomm_image (e : G ≃* H) (na : ¬ IsMulCommutative G) :
    ¬ IsMulCommutative H := by
  intro comm
  exact na ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, comm.is_comm.comm])⟩⟩

end BabaiDiameter
