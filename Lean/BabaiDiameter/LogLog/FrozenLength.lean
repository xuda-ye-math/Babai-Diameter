import BabaiDiameter.LogLog.FrozenTests

/-! Length of a signed sum of elements from the translation window. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real

variable {M G : Type} [AddCommGroup M] [Group G] {Z m n : ℕ}
  {S : Finset G} {a : G → M →+ M} {X : Set M}

theorem pieces {short : M → ℝ} (zero : short 0 = 0)
    (sub : ∀ x y, short (x+y) ≤ short x + short y)
    {B : ℝ} (l : List M) (le : ∀ x ∈ l, short x ≤ B) : short l.sum ≤ l.length * B := by
  induction l with
  | nil => simp [zero]
  | cons x l ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*B)]
    exact (sub _ _).trans (add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy]))))

end BabaiDiameter.LogLog.Frozen
