import BabaiDiameter.Transfer.Motion
import BabaiDiameter.Transfer.Endpoint

/-! With high probability both inputs of the principal commutator have
small motion on the projection. The same auxiliary weight bounds the two motions. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

theorem Regime.motion_scale {k X : ℝ} (reg : Regime k X) :
    6 / radiusScale k X ≤ selectionError k * minorWeight k X ^ 2 := by
  have xp := reg.positive
  have qp := reg.scale_two
  apply le_trans _ (mul_le_mul_of_nonneg_right reg.inverse_le_error (sq_nonneg _))
  rw [one_div,← div_eq_inv_mul,div_le_div_iff₀ (by linarith) xp,
    minorWeight,← exp_nat_mul,Nat.cast_ofNat,radiusScale,← exp_add]
  have le : 6*X ≤ X^2 := by linarith only [xp,mul_le_mul_of_nonneg_right reg.large xp.le]
  apply le.trans
  rw [← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [reg.log_pos,reg.parameter_bounds.1]

theorem bad_pair_probability {α : Type*} (μ : Law α) (f g : α → ℝ) {t b : ℝ} (tp : 0 < t)
    (le : (μ.ex fun x => f x ^ 2) + (μ.ex fun x => g x ^ 2) ≤ b*t^2) :
    μ.pr (fun x => t < f x ∨ t < g x) ≤ b := by
  classical
  apply le_of_mul_le_mul_right _ (pow_pos tp 2)
  rw [Law.pr_eq,← Law.ex_mul_const]
  apply le_trans _ le
  rw [← Law.ex_add]
  apply μ.ex_mono
  intro x
  split
  · next high =>
    rw [one_mul]
    exact high.elim
      (fun h => (pow_le_pow_left₀ tp.le h.le 2).trans (le_add_of_nonneg_right (sq_nonneg _)))
      (fun h => (pow_le_pow_left₀ tp.le h.le 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
  rw [zero_mul]
  positivity

namespace CutData
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

noncomputable def input (h : FailedWindow k X S v R A r) (i : ℕ) (g : G) := g*h.witness i*g⁻¹

theorem endpoint_displacement {τ : Law G} (le : |τ.ex c.test - c.test 1| ≤ 1/radiusScale k X) :
    (τ.ex fun g => (regularAction G).motion c.E (input h i g) ^ 2) ≤ 3/radiusScale k X := by
  have reg := h.critical.regime
  have xp := reg.positive
  have qp := h.critical.radius_exceeds
  apply ((regularAction G).motion_endpoint c.projection _ _ le).trans
  have rank : (c.E.rank:ℝ) ≤ X^2 := (Nat.cast_le.mpr c.rank.le).trans h.rank_max
  have up := pow_le_pow_left₀ ((regularAction G).motion_pos _ _) c.witness_motion 2
  apply (add_le_add_left (mul_le_mul up rank (Nat.cast_nonneg _) (sq_nonneg _))
    (2*(1/radiusScale k X))).trans
  have d : 4*X^2 ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (m:=3) (by norm_num))
    rw [pow_succ X 2,mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (sq_nonneg X)
  field_simp
  linarith only [d]

def bad (g : G) : Prop :=
  minorWeight k X < (regularAction G).motion c.E (input h i g) ∨
  minorWeight k X < (regularAction G).motion c.E (input h i (g*h.conjugator i))

theorem rare : s.principal.pr c.bad ≤ selectionError k := by
  have a := c.endpoint_displacement c.endpoint.1
  have b := c.endpoint_displacement c.endpoint.2
  rw [FailedWindow.Selected.translated,Law.ex_map] at b
  apply bad_pair_probability s.principal (fun g => (regularAction G).motion c.E (input h i g))
    (fun g => (regularAction G).motion c.E (input h i (g*h.conjugator i))) (minorWeight_pos k X)
  apply le_trans (add_le_add a b)
  rw [← add_div,show (3:ℝ)+3 = 6 by norm_num]
  exact h.critical.regime.motion_scale

end CutData
end BabaiDiameter
