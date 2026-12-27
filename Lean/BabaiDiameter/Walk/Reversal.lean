import BabaiDiameter.Walk.Information

/-! Reversing the traversals of a symmetric walk. The log density ratio
of the two directions is a discrete gradient. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset

def SymmetricLaw {G : Type*} [Group G] (σ : Law G) : Prop := ∀ s, σ.mass s⁻¹ = σ.mass s

theorem reverse_sum {G : Type*} [Group G] [Fintype G] (f : G → G → ℝ) :
    ∑ g, ∑ s, f (s*g) s⁻¹ = ∑ g, ∑ s, f g s := by
  rw [sum_comm]
  have tr (s : G) : ∑ g, f (s*g) s⁻¹ = ∑ g, f g s⁻¹ :=
    Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun _ => rfl)
  simp_rw [tr]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)

namespace Tilt
variable {G : Type*} [Group G] [Fintype G] {a B : ℝ} {σ τ : Law G}
  (T : Tilt σ τ a B)

theorem endpoints {g s : G} (h : 0 < T.edge g s) :
    0 < T.occupation g ∧ 0 < T.occupation (s*g) := by
  constructor
  · exact h.trans_le ((single_le_sum (fun i _ => T.edge_nonneg g i) (mem_univ s)).trans (T.row_le g))
  · have le := single_le_sum (f:=fun i => T.edge (i⁻¹*(s*g)) i)
      (fun i _ => T.edge_nonneg _ _) (mem_univ s)
    rw [inv_mul_cancel_left] at le
    rw [← T.incoming]
    exact (h.trans_le le).trans_le (le_add_of_nonneg_right (Law.mass_nonneg _ _))

theorem positive_factors {g : G} (h : 0 < T.occupation g) :
    0 < T.base.mass g ∧ 0 < T.potential g :=
  ⟨pos_of_mul_pos_right (pos_of_mul_pos_left h (T.potential_nonneg _)) T.positive.le,
    pos_of_mul_pos_right h (mul_nonneg T.positive.le (T.base.mass_nonneg _))⟩

theorem letter {g s : G} (h : 0 < T.edge g s) : 0 < σ.mass s :=
  pos_of_mul_pos_right (pos_of_mul_pos_left h (T.potential_nonneg _))
    (mul_nonneg (mul_nonneg T.positive.le (survival_pos T.scale).le) (T.base.mass_nonneg _))

theorem reverse_positive (symm : SymmetricLaw σ) {g s : G} (h : 0 < T.edge g s) :
    0 < T.edge (s*g) s⁻¹ := by
  rw [edge,inv_mul_cancel_left,symm]
  obtain ⟨a,b⟩ := T.endpoints h
  exact mul_pos (mul_pos (mul_pos (mul_pos T.positive (survival_pos T.scale))
    (T.positive_factors b).1) (T.letter h)) (T.positive_factors a).2

theorem reverse_support (symm : SymmetricLaw σ) (g s : G) :
    0 < T.edge g s ↔ 0 < T.edge (s*g) s⁻¹ := by
  refine ⟨T.reverse_positive symm,fun h => ?_⟩
  simpa only [inv_mul_cancel_left,inv_inv] using T.reverse_positive symm h

theorem edge_gradient (symm : SymmetricLaw σ) (g s : G) :
    T.edge g s * (log (T.edge g s) - log (T.edge (s*g) s⁻¹)) =
      T.edge g s * (T.score (s*g) - T.score g) := by
  rcases (T.edge_nonneg g s).eq_or_lt with eq|hp
  · rw [← eq,zero_mul,zero_mul]
  apply congrArg (T.edge g s * ·)
  obtain ⟨x,y⟩ := T.endpoints hp
  obtain ⟨bx,hx⟩ := T.positive_factors x
  obtain ⟨by',hy⟩ := T.positive_factors y
  have u := T.letter hp
  have p := mul_pos T.positive (survival_pos T.scale)
  rw [edge,edge,symm,inv_mul_cancel_left,
    log_mul (mul_pos (mul_pos p bx) u).ne' hy.ne',
    log_mul (mul_pos (mul_pos p by') u).ne' hx.ne',
    log_mul (mul_pos p bx).ne' u.ne',log_mul (mul_pos p by').ne' u.ne',
    log_mul p.ne' bx.ne',log_mul p.ne' by'.ne',score,score]
  ring

end Tilt
end BabaiDiameter
