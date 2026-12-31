import BabaiDiameter.LogLog.FrozenOrbitProfile

/-! Radius bookkeeping for the two stages of a refinement. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}

theorem reach_nonneg : 0 ≤ reach Z j := by unfold reach; positivity

theorem inner_reach (large : 10^10 ≤ Z) :
    2*(Z:ℝ)^96 + (reach Z j + (Z:ℝ)^4) ≤ reach Z (j+1) := by
  have z : (3:ℝ) ≤ Z := by exact_mod_cast (show 3 ≤ Z by omega)
  have one : (1:ℝ) ≤ Z := by linarith only [z]
  have fit : 3*(Z:ℝ)^96 ≤ (Z:ℝ)^110 := by
    apply (mul_le_mul_of_nonneg_right z (by positivity)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ one (by decide)
  unfold reach
  rw [Nat.cast_succ,add_mul,one_mul]
  linarith only [fit,pow_le_pow_right₀ one (by decide : 4 ≤ 96)]

theorem outer_reach (large : 10^10 ≤ Z) : 4*(Z:ℝ) ≤ (Z:ℝ)^4 := by
  have z : (4:ℝ) ≤ Z := by exact_mod_cast (show 4 ≤ Z by omega)
  apply (mul_le_mul_of_nonneg_right z (by positivity)).trans
  rw [← sq]
  exact pow_le_pow_right₀ (by linarith only [z]) (by decide)

theorem generator_cost (large : 10^10 ≤ Z) :
    (Z:ℝ)^276 + 2*(4*(Z:ℝ)) ≤ (Z:ℝ)^277 := by
  have z : (9:ℝ) ≤ Z := by exact_mod_cast (show 9 ≤ Z by omega)
  have one : (1:ℝ) ≤ Z := by linarith only [z]
  rw [pow_succ' (Z:ℝ) 276]
  apply le_trans _ (mul_le_mul_of_nonneg_right z (by positivity))
  linarith only [le_self_pow₀ one (by decide : 276 ≠ 0)]

variable [C.Normal] {p : Profile C l Z} {inc : B ≤ C}

theorem pull_after {D : Subgroup G} {h g : G} (a : B ≤ C) (b : D ≤ C)
    {x : Additive B} {y : Additive D} (eq : y.toMul.val = h⁻¹*x.toMul.val*h) :
    pull b g y = pull a (h*g) x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [pull_value,pull_value,eq,mul_inv_rev]
  simp only [mul_assoc]

theorem Profile.Tiny.after {D : Subgroup G} {h : G} (b : D ≤ C)
    (geom : Geometry (wordBalls T) l) {r s : ℝ} {x : Additive B} {y : Additive D}
    (tiny : p.Tiny inc x r) (fit : l h + s ≤ r)
    (eq : y.toMul.val = h⁻¹*x.toMul.val*h) : p.Tiny b y s := by
  intro χ hc g hg
  rw [pull_after (g:=g) inc b eq]
  exact tiny χ hc _ ((geom.subadd _ _).trans ((add_le_add le_rfl hg).trans fit))

end BabaiDiameter.LogLog.Frozen
