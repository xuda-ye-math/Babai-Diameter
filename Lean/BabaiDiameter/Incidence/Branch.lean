import BabaiDiameter.Incidence.Graph

/-! A certificate that a subtree of the flag recursion avoids a given root. -/
set_option autoImplicit false
namespace BabaiDiameter.Incidence
open Port

variable {b : ℕ} {r v : Vertex b} {i j : Port} {l : ℕ}

structure Away (r v : Vertex b) (i : Port) (l : ℕ) : Prop where
  lastStep : (trace r v).head? = some i
  room : (trace r v).length + l ≤ b

theorem Away.ne (a : Away r v i l) : v ≠ r := by
  rintro rfl
  have h := a.lastStep
  simp at h

theorem depart (v : Vertex b) (i : Port) (le : l+1 ≤ b) :
    Away v (cross v i) i l := by
  have h := trace_extend v v i (by simp) (by simp; omega)
  constructor <;> simp [h]; omega

theorem Away.next (a : Away r v i (l+1)) (diff : j ≠ i) :
    Away r (cross v j) j l := by
  have ne : (trace r v).head? ≠ some j := by rw [a.lastStep]; exact fun h => diff (Option.some.inj h.symm)
  have h := a.room
  have eq := trace_extend r v j ne (by omega)
  constructor <;> simp [eq]; omega


end BabaiDiameter.Incidence
