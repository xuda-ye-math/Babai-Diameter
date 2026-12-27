import BabaiDiameter.Flags.Basic

/-! The incoming spaces at a vertex are unchanged by arbitrary resampling at that vertex. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable {ρ : H →* (V ≃ₗ[K] V)} {C : FieldAt b (Submodule K V)} {A A' : FieldAt b H}
  {r v : Vertex b} {l : ℕ} {i : Port}

theorem away (same : ∀ u ≠ r, A u = A' u) (a : Away r v i l) :
    flag ρ C A l v i = flag ρ C A' l v i := by
  induction l generalizing v i with
  | zero => rfl
  | succ l ih =>
    have L := ih (a.next (left_ne i))
    have R := ih (a.next (right_ne i))
    simp only [flag,same _ a.ne]
    congr 1
    funext j
    rw [incoming,incoming,L,R]

theorem unaffected (same : ∀ u ≠ v, A u = A' u) (le : l+1 ≤ b) :
    flag ρ C A l (cross v i) i = flag ρ C A' l (cross v i) i :=
  away same (depart v i le)


end BabaiDiameter.Flags
