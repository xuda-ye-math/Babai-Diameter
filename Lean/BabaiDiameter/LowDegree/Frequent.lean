import BabaiDiameter.LowDegree.Tests

/-! A uniform lower bound on noncommutation from a separating list of conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

variable [Fintype G]

theorem Tests.hit (h : Tests z r) (small : (r:ℝ) ≤ 10^40) (nx : x ≠ 1) :
    1/10^40 ≤ (unif G).pr (fun g => ⁅x,g*z*g⁻¹⁆ ≠ 1) := by
  obtain ⟨m,le,f,t⟩ := h
  let E := fun g => ¬ Commute x (MulAut.conj g z)
  have p : (unif G).pr (fun g => ∃ i, E (g * f i)) = 1 := by
    apply Law.pr_eq_one
    intro g
    by_contra! no
    apply nx
    apply (MulAut.conj g).symm.injective
    rw [map_one]
    apply t
    intro i
    have c : Commute x (MulAut.conj (g*f i) z) := not_not.mp (no i)
    rw [map_mul,MulAut.mul_apply] at c
    simpa only [MulEquiv.symm_apply_apply] using c.map (MulAut.conj g).symm
  have upper := Law.pr_exists_le_card_mul_const (unif G)
    (E:=fun i g => E (g*f i)) (fun i => (right (f i) E).le)
  rw [p,Fintype.card_fin] at upper
  have q := upper.trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr le).trans small) ((unif G).pr_nonneg _))
  rw [← div_le_iff₀' (by positivity : (0:ℝ) < 10^40)] at q
  simpa only [E,ne_eq,commutatorElement_eq_one_iff_commute,MulAut.conj_apply] using q

end BabaiDiameter.LowDegree
