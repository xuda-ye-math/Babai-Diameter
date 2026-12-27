import BabaiDiameter.Transfer.Projected

/-! The upper part of the first moment has uniformly small mass. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m}

theorem Regime.cut_distance_small (reg : Regime k X) :
    6 * X^6 / radiusScale k X ≤ selectionError k := by
  apply le_trans _ reg.inverse_le_error
  have xp := reg.positive
  rw [div_le_div_iff₀ (show 0 < radiusScale k X from exp_pos _) xp,one_mul]
  apply le_trans _ (reg.dominates_fixed (m:=8) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right (by linarith [reg.large] : 6 ≤ X)
    (by positivity : 0 ≤ X^7)]

namespace CutData
variable [IsSimpleGroup G] (c : CutData s l)

omit [IsSimpleGroup G] in
theorem input_cost (s : h.Selected i j m) :
    minorWeight k X * s.principal.ex (cost h s) ≤ 5 * s.value := by
  have steps := s.step_component (fun g => displacement s.vector g ^ 2) (fun _ => sq_nonneg _)
  have a := steps.2.2.1
  have b := steps.2.2.2.1
  have from_input (μ : Law G) :
      (signedOrbit μ (h.witness i)).ex (fun y => displacement s.vector y^2) =
      μ.ex (fun g => displacement s.vector (input h i g) ^ 2) :=
    signedOrbit_even _ _ _ (fun y => by rw [displacement_inv])
  change minorWeight k X * (signedOrbit s.principal (h.witness i)).ex _ ≤
    stepWeight k X m * s.value at a
  change minorWeight k X * (signedOrbit s.translated (h.witness i)).ex _ ≤
    stepWeight k X m * s.value at b
  rw [from_input] at a
  rw [from_input,FailedWindow.Selected.translated,Law.ex_map] at b
  unfold cost
  rw [Law.ex_add]
  linarith only [a,b,mul_le_mul_of_nonneg_right
    (h.critical.regime.stepWeight_upper s.weight_index.le) s.value_nonneg,s.value_nonneg]

theorem principal_projection :
    s.components.main.ex (projected c.E s.vector) ≤ 516 * selectionError k * s.value := by
  classical
  have reg := h.critical.regime
  have mp := minorWeight_pos k X
  have mle : minorWeight k X ≤ selectionError k :=
    (reg.minorWeight_error s.weight_index.le).trans (mul_le_of_le_one_right
      reg.error_pos.le (weight_le _))
  have a := mul_le_mul_of_nonneg_left (input_cost s) mp.le
  have b := mul_le_mul_of_nonneg_right mle s.value_nonneg
  have u := s.principal_event c.small c.bad
  have v' := mul_le_mul_of_nonneg_right c.rare s.value_nonneg
  change (signedOrbit s.principal (h.witness (i+1))).ex _ ≤ _
  rw [signedOrbit_ex]
  apply le_trans (b:=s.principal.ex (fun g =>
    50 * minorWeight k X ^ 2 * cost h s g +
      if c.bad g then quadratic v (h.witness (i+1)) s.center g else 0))
  · apply s.principal.ex_mono
    intro g
    split
    · apply (c.exceptional_energy g).trans
      exact le_add_of_nonneg_left (by unfold cost; positivity)
    · next good => rw [add_zero]; exact c.good_energy good
  rw [Law.ex_add,Law.ex_const_mul]
  linarith only [a,b,u,v']

theorem original_projection : hs s.original c.E ≤ 716 * selectionError k * s.value := by
  rw [FailedWindow.Selected.original,projected_trace c.projection]
  have rem := (s.remainder_mono (projected_le c.projection s.vector)).trans (s.rest c.small)
  have nn := s.stepLaw.ex_nonneg (projected c.E s.vector) (fun _ => sq_nonneg _)
  apply (le_mul_of_one_le_left nn (stepWeight_min k X m)).trans
  unfold FailedWindow.Selected.remainder at rem
  linarith only [rem,c.principal_projection]

theorem spectral_mass : hs c.first c.E₀ ≤ 717 * selectionError k * s.value := by
  have dist : (c.E₀-c.E).frobeniusNorm ≤ selectionError k := by
    rw [frobeniusNorm_sub_comm]
    exact c.distance.trans h.critical.regime.cut_distance_small
  have le := (hs_le s.original (c.E₀-c.E)).trans
    (mul_le_mul s.original_norm dist (frobeniusNorm_nonneg _) s.value_nonneg)
  rw [hs_sub] at le
  linarith only [le,c.mass_le,c.original_projection]

end CutData
end BabaiDiameter
