import BabaiDiameter.Mixing.DualSpread

/-! Ordered incidences at a vertex of a three-regular bipartite graph. -/
set_option autoImplicit false
namespace BabaiDiameter.Incidence

inductive Port
  | first | middle | last
  deriving DecidableEq

namespace Port

instance : Fintype Port := ⟨{first,middle,last},by intro i; cases i <;> simp⟩

def left : Port → Port
  | first => middle
  | middle => first
  | last => first

def right : Port → Port
  | first => last
  | middle => last
  | last => middle

def rev : Port → Port
  | first => last
  | middle => middle
  | last => first

theorem left_ne (i : Port) : left i ≠ i := by cases i <;> decide
theorem right_ne (i : Port) : right i ≠ i := by cases i <;> decide
@[simp] theorem rev_rev (i : Port) : rev (rev i) = i := by cases i <;> rfl
theorem left_rev (i : Port) : left (rev i) = rev (right i) := by cases i <;> rfl
theorem right_rev (i : Port) : right (rev i) = rev (left i) := by cases i <;> rfl

theorem card : Fintype.card Port = 3 := by decide

end Port
end BabaiDiameter.Incidence
