import BabaiDiameter.Stated.Cycles

/-! Small-displacement elements in the linear and unitary models. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Equiv
open scoped commutatorElement

theorem det_comm (a b : Perm I) : (perm (K:=K) ⁅a,b⁆ : Matrix I I K).det = 1 := by
  have eq : Perm.sign ⁅a,b⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  rw [coe_perm,det_permutation,map_inv,eq]
  simp

theorem orthogonal (s : Perm I) {q : ℕ} (hq : q ≠ 0) :
    ((perm (K:=K) s : Matrix I I K).map (· ^ q))ᵀ * (perm (K:=K) s : Matrix I I K) = 1 := by
  have fixed : (perm (K:=K) s : Matrix I I K).map (· ^ q) = (perm (K:=K) s : Matrix I I K) := by
    ext i j
    simp only [Matrix.map_apply,entry]
    split <;> simp [hq]
  rw [fixed,coe_perm,transpose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one]

theorem linear_root {n : ℕ} (hn : 3 ≤ n) : HasRoot (StatedSL n K) := by
  obtain ⟨a,b,ne,sz⟩ := small_cycle hn
  apply hasRoot _ ne (sz.trans (by decide))
  apply Subgroup.subset_closure
  exact det_comm a b

theorem unitary_root {n q : ℕ} (hn : 3 ≤ n) (hq : q ≠ 0) :
    HasRoot (StatedSU n q K) := by
  obtain ⟨a,b,ne,sz⟩ := small_cycle hn
  apply hasRoot _ ne (sz.trans (by decide))
  apply Subgroup.subset_closure
  exact ⟨det_comm a b,orthogonal _ hq⟩

end BabaiDiameter.Stated
