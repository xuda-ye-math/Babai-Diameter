import BabaiDiameter.Stated.Cycles

/-! The derived isometry group contains short permutations of hyperbolic pairs. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Equiv
open scoped commutatorElement

theorem iso {Q : (I → K) → K} (s : Perm I) (inv : ∀ v, Q (fun i => v (s⁻¹ i)) = Q v) :
    perm s ∈ CFSG.MatrixModel.isometryCore Q := by
  apply Subgroup.subset_closure
  intro v
  rw [coe_perm,permMatrix_mulVec]
  exact inv v

theorem root_comm {Q : (I → K) → K} (s t : Perm I)
    (a : ∀ v, Q (fun i => v (s⁻¹ i)) = Q v) (b : ∀ v, Q (fun i => v (t⁻¹ i)) = Q v)
    (ne : ⁅s,t⁆ ≠ 1) (low : (⁅s,t⁆).support.card ≤ 100) : HasRoot (StatedOmega Q) := by
  apply hasRoot _ ne low
  rw [map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (iso s a) (iso t b)

theorem plus_root {n : ℕ} (hn : 3 ≤ n) :
    HasRoot (StatedOmega (StatedQuadPlus n K)) := by
  obtain ⟨a,b,ne,sz⟩ := small_cycle hn
  have stable : ∀ s : Perm (Fin n), ∀ v, StatedQuadPlus n K (fun i => v ((s.sumCongr s)⁻¹ i)) =
      StatedQuadPlus n K v := by
    intro s v
    exact Equiv.sum_comp (s⁻¹ : Perm (Fin n)) (fun i => v (.inl i) * v (.inr i))
  apply root_comm _ _ (stable a) (stable b)
  · rw [← comm_sum]
    exact sum_ne ne _
  · rw [← comm_sum,support_sum]
    omega

variable {J : Type} [Fintype J] [DecidableEq J]
theorem paired {n : ℕ} (hn : 3 ≤ n) (Q : (Fin n ⊕ Fin n ⊕ J → K) → K)
    (stable : ∀ s : Perm (Fin n), ∀ v, Q (fun i => v ((s.sumCongr (s.sumCongr 1))⁻¹ i)) = Q v) :
    HasRoot (StatedOmega Q) := by
  obtain ⟨a,b,ne,sz⟩ := small_cycle hn
  apply root_comm _ _ (stable a) (stable b)
  · rw [← comm_sum]
    exact sum_ne ne _
  · rw [← comm_sum,← comm_sum,support_sum,support_sum]
    have t : (⁅(1 : Perm J),(1 : Perm J)⁆).support.card = 0 :=
      Perm.card_support_eq_zero.mpr (commutatorElement_eq_one_iff_mul_comm.mpr rfl)
    omega

end BabaiDiameter.Stated
