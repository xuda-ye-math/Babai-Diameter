import BabaiDiameter.Stated.Quadratic

/-! Short elements of the odd and nonsplit even orthogonal groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Equiv

theorem odd_root {n : ℕ} (hn : 3 ≤ n) :
    HasRoot (StatedOmega (StatedQuadOdd n K)) := by
  apply paired hn
  intro s v
  exact congrArg (fun z : K => z + v (.inr (.inr ())) ^ 2)
    (Equiv.sum_comp (s⁻¹ : Perm (Fin n)) (fun i => v (.inl i) * v (.inr (.inl i))))

theorem minus_root {n : ℕ} (hn : 4 ≤ n) (b c : K) :
    HasRoot (StatedOmega (StatedQuadMinus n K b c)) := by
  apply paired (show 3 ≤ n-1 by omega)
  intro s v
  exact congrArg (fun z : K => z + v (.inr (.inr 0)) ^ 2 +
    b * v (.inr (.inr 0)) * v (.inr (.inr 1)) + c * v (.inr (.inr 1)) ^ 2)
    (Equiv.sum_comp (s⁻¹ : Perm (Fin (n-1))) (fun i => v (.inl i) * v (.inr (.inl i))))

end BabaiDiameter.Stated
