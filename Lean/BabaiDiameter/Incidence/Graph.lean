import BabaiDiameter.Incidence.Words

/-! A three-regular bipartite graph with no short non-backtracking returns. -/
set_option autoImplicit false
namespace BabaiDiameter.Incidence
open Port

variable {b : ℕ}

def reflect (b : ℕ) (i : Port) : Equiv.Perm (Words b) :=
  let f := fun w : Words b => (⟨toggle b i w.val,toggle_short i w.property⟩ : Words b)
  have inv : Function.Involutive f := fun w => Subtype.ext (twice i w.property)
  ⟨f,f,inv,inv⟩

abbrev Index (b : ℕ) := Equiv.Perm (Words b)
abbrev Vertex (b : ℕ) := Bool × Index b
abbrev Edge (b : ℕ) := Index b × Port

def cross (v : Vertex b) (i : Port) : Vertex b :=
  (!v.1,v.2.trans (reflect b i))

def edge (v : Vertex b) (i : Port) : Edge b :=
  (if v.1 then (cross v i).2 else v.2,i)

@[simp] theorem cross_cross (v : Vertex b) (i : Port) : cross (cross v i) i = v := by
  refine Prod.ext (by simp [cross]) ?_
  exact Equiv.ext fun w => Subtype.ext (twice i (v.2 w).property)

@[simp] theorem edge_cross (v : Vertex b) (i : Port) : edge (cross v i) i = edge v i := by
  have e : (cross v i).1 = !v.1 := rfl
  unfold edge
  rw [cross_cross,e]
  cases v.1 <;> rfl

def source (e : Edge b) : Vertex b := (false,e.1)

@[simp] theorem at_source (e : Edge b) : edge (source e) e.2 = e := rfl

def trace (r v : Vertex b) : List Port := (v.2 (r.2.symm (empty b))).val

@[simp] theorem trace_self (r : Vertex b) : trace r r = [] := by
  simp only [trace,Equiv.apply_symm_apply]
  rfl

theorem trace_extend (r v : Vertex b) (i : Port) (ne : (trace r v).head? ≠ some i)
    (le : (trace r v).length < b) : trace r (cross v i) = i :: trace r v :=
  push i ne le


end BabaiDiameter.Incidence
