import BabaiDiameter.Layers.Controlled

/-! The length recurrence for generators of all derived terms of a normal subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]
variable [Finite G] {B : BallSystem G} {S : Finset G} {s X r t : ℝ}
  {W : Subgroup G} [W.Normal] (a : Generating B S s X)
include a

theorem Generating.next (hr : 0 ≤ r) (c : Controlled B r W) :
    Controlled B (overhead s X + 4*r) ⁅W,W⁆ := by
  obtain ⟨A,h,sub⟩ := c
  rw [← normal_pairs h]
  apply a.closure_cost (by positivity)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact B.mono (by linarith : 2*r+2*r ≤ 4*r)
    (B.commutator hr hr (sub hx) (sub hy))

theorem Generating.words (hr : 0 ≤ r) (c : Controlled B r W) (i : ℕ) :
    Controlled B (4^i*r + overhead s X/3*(4^i-1)) (term W i) := by
  induction i with
  | zero => simpa using c
  | succ i ih =>
    have p := overhead_nn (X:=X) a.pos
    have le := one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 4)
    have nn := sub_nonneg.mpr le
    rw [succ,pow_succ]
    exact (a.next (by positivity) ih).mono (by apply le_of_eq; ring)

theorem Generating.bound (hr : 0 ≤ r) (c : Controlled B r W) {i l : ℕ} (le : i ≤ l)
    (fit : 4^l * (r + overhead s X) ≤ t) : Controlled B t (term W i) := by
  have p := overhead_nn (X:=X) a.pos
  refine (a.words hr c i).mono (le_trans ?_ fit)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) le) (add_nonneg hr p))
  linarith only [p,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) i) p]


end BabaiDiameter.Layers
