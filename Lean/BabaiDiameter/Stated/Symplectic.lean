import BabaiDiameter.Stated.Cycles

/-! An equal permutation in both hyperbolic blocks preserves the symplectic form. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Equiv
open scoped commutatorElement

theorem gram (s : Perm I) (J : Matrix I I K)
    (h : ∀ i j, J (s i) (s j) = J i j) :
    (perm (K:=K) s : Matrix I I K)ᵀ * J * (perm (K:=K) s : Matrix I I K) = J := by
  rw [coe_perm,transpose_permMatrix,inv_inv,Perm.permMatrix,Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  exact h i j

theorem symplectic_root {n : ℕ} (hn : 3 ≤ n) : HasRoot (StatedSp n K) := by
  obtain ⟨a,b,ne,sz⟩ := small_cycle hn
  apply hasRoot _ (sum_ne ne ⁅a,b⁆) (by rw [support_sum]; omega)
  apply Subgroup.subset_closure
  apply gram
  intro i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

end BabaiDiameter.Stated
