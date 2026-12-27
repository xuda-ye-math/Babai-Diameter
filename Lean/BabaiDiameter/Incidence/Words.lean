import BabaiDiameter.Incidence.Port

/-! A finite state space recording words of bounded length. -/
set_option autoImplicit false
namespace BabaiDiameter.Incidence
open Port

def Words (b : ℕ) := {w : List Port // w.length ≤ b}

variable {b : ℕ}

def empty (b : ℕ) : Words b := ⟨[],Nat.zero_le _⟩

instance (b : ℕ) : Nonempty (Words b) := ⟨empty b⟩

instance (b : ℕ) : Finite (Words b) := by
  let f : (Σ n : Fin (b+1), Fin n.val → Port) → Words b :=
    fun ⟨n,p⟩ => ⟨List.ofFn p,by simp only [List.length_ofFn]; exact Nat.le_of_lt_succ n.isLt⟩
  apply Finite.of_surjective f
  intro w
  refine ⟨⟨⟨w.val.length,Nat.lt_succ_of_le w.property⟩,w.val.get⟩,?_⟩
  exact Subtype.ext (List.ofFn_get w.val)

def toggle (b : ℕ) (i : Port) (w : List Port) : List Port :=
  if w.head? = some i then
    if w.tail.head? = some i then w else w.tail
  else if w.length < b then i :: w else w

theorem push (i : Port) {w : List Port} (fresh : w.head? ≠ some i) (short : w.length < b) :
    toggle b i w = i :: w := by simp [toggle,fresh,short]

theorem pop (i : Port) {w : List Port} (fresh : w.head? ≠ some i) :
    toggle b i (i :: w) = w := by simp [toggle,fresh]

theorem toggle_short (i : Port) {w : List Port} (le : w.length ≤ b) :
    (toggle b i w).length ≤ b := by
  unfold toggle
  split_ifs <;> simp_all; omega

theorem twice (i : Port) {w : List Port} (le : w.length ≤ b) :
    toggle b i (toggle b i w) = w := by
  by_cases h : w.head? = some i
  · cases w with
    | nil => simp at h
    | cons j w =>
      have eq : j = i := by simpa using h
      subst j
      by_cases next : w.head? = some i
      · simp [toggle,next]
      · rw [pop _ next,push _ next (by simpa using le)]
  by_cases lt : w.length < b
  · rw [push _ h lt,pop _ h]
  · simp [toggle,h,lt]


end BabaiDiameter.Incidence
