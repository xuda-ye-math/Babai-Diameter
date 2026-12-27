import BabaiDiameter.ClassSize.Cover

/-! Commuting with two elements modulo the center implies commuting exactly with their commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

theorem fixed (a b : H) (h : a ∈ Subgroup.center H) :
    MulAut.conj a b = b := by
  rw [MulAut.conj_apply,← Subgroup.mem_center_iff.mp h b,mul_inv_cancel_right]

theorem lift_pair (cen : π.ker ≤ Subgroup.center H) {x a b : H}
    (ca : Commute (π x) (π a)) (cb : Commute (π x) (π b)) :
    Commute x ⁅a,b⁆ := by
  have p : ⁅x,a⁆ ∈ Subgroup.center H := cen (MonoidHom.mem_ker.mpr
    ((map_commutatorElement π _ _).trans ca.commutator_eq))
  have q : ⁅x,b⁆ ∈ Subgroup.center H := cen (MonoidHom.mem_ker.mpr
    ((map_commutatorElement π _ _).trans cb.commutator_eq))
  have e : MulAut.conj x ⁅a,b⁆ = ⁅a,b⁆ := by
    rw [map_commutatorElement,conj_eq_commutatorElement_mul,conj_eq_commutatorElement_mul,
      commutatorElement_mul_left_eq_conj_mul,← MulAut.conj_apply,fixed _ _ p,
      (show Commute ⁅x,a⁆ (⁅x,b⁆*b) from (Subgroup.mem_center_iff.mp p _).symm).commutator_eq,
      mul_one,commutatorElement_mul_right_eq_mul_conj,
      (show Commute a ⁅x,b⁆ from Subgroup.mem_center_iff.mp q _).commutator_eq,
      one_mul,← MulAut.conj_apply,fixed _ _ q]
  exact mul_inv_eq_iff_eq_mul.mp e

end BabaiDiameter.LowDegree
