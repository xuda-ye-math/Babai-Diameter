import BabaiDiameter.Width.Uniform

/-! Bounded convolution restores mixing after a commutator step. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

theorem numerical {d a : ℝ} (deg : 2 ≤ d)
    {z : ℂ} (error : ‖z - (d:ℂ)⁻¹‖ ≤ 2*a*d) :
    ‖z/(d:ℂ)‖ ≤ 2*a+1/4 := by
  have p : 0 < d := by linarith
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p]
  apply (norm_le_norm_sub_add z (d:ℂ)⁻¹).trans
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg p.le,add_mul]
  apply add_le_add error
  rw [inv_le_iff_one_le_mul₀ p]
  nlinarith only [deg,sq_nonneg (d-2)]

theorem Mix.bracket [Group.IsPerfect G] (h : Mix μ a) :
    Mix (Width.bracket μ μ) (2*a+1/4) := by
  have pos := h.nn
  refine ⟨h.central.bracket h.central,by positivity,?_⟩
  intro d ρ irr act
  have err := h.bracket_error ρ
  rw [full_uniform ρ irr] at err
  have deg : (2:ℝ) ≤ Fintype.card (Fin d) := by exact_mod_cast degree ρ act
  refine ⟨_,scalar ρ irr (h.central.bracket h.central),?_⟩
  have bound := numerical (z:=cx (Width.bracket μ μ) ρ.character) deg
    (by rw [Complex.ofReal_natCast]; exact err)
  rwa [Complex.ofReal_natCast] at bound

omit [Fintype G] in
noncomputable def four (μ : Law G) : Law G :=
  convolve (convolve μ μ) (convolve μ μ)

theorem Mix.refresh [Group.IsPerfect G] (h : Mix μ (1/8)) :
    Mix (four (Width.bracket μ μ)) (1/8) := by
  have k := h.bracket.product h.bracket
  exact (k.product k).mono (by norm_num)

end BabaiDiameter.Width
