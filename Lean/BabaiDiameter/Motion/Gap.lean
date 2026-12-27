import BabaiDiameter.Motion.Phase

/-! Testing the coefficient obstruction directly on a normalized matrix. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace BabaiDiameter.Motion
open Matrix HS

noncomputable def gapMargin : ℝ := 1/10^104

variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
    {Ω S : Finset G} {ε : ℝ} {M : G → Matrix I I ℂ}
    (h : LocalModel Ω ε M) (sub : S ⊆ Ω)
    (miss : 1 - gapMargin < minCoeff M S)
include h sub miss

theorem phase_unit {D : Matrix I I ℂ} (u : D.frobeniusNorm = 1) :
    ∃ y ∈ S, y ≠ 1 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ speed D (M y) c ≤ 1/10^51 := by
  let : Nonempty I := h.dimension
  have hi := lt_of_lt_of_le miss (minCoeff_le_max (M := M) (C := S) (density u))
  have ne : ∃ y ∈ S, y ≠ 1 := by
    by_contra! no
    rw [maxCoeff_empty no] at hi
    norm_num [gapMargin] at hi
  obtain ⟨y,hy,ny,ey⟩ := maxCoeff_witness (ρ := D*Dᴴ) (M := M) ne
  rw [ey,state_pair] at hi
  obtain ⟨c,hc,eq⟩ := phase_speed u (h.unitary _ (sub hy))
  refine ⟨y,hy,ny,c,hc,?_⟩
  unfold gapMargin at hi
  nlinarith only [hi,eq]

theorem phase_failure (B : Matrix I I ℂ) :
    ∃ y ∈ S, y ≠ 1 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ speed B (M y) c ≤ B.frobeniusNorm/10^51 := by
  let : Nonempty I := h.dimension
  rcases (frobeniusNorm_nonneg B).eq_or_lt with zero | pos
  · have ne : ∃ y ∈ S, y ≠ 1 := by
      by_contra! no
      rw [minCoeff_empty no] at miss
      norm_num [gapMargin] at miss
    obtain ⟨y,hy,ny⟩ := ne
    refine ⟨y,hy,ny,1,norm_one,?_⟩
    simp [speed,frobeniusNorm_eq_zero.mp zero.symm]
  obtain ⟨D,u,eq⟩ := rescale pos
  obtain ⟨y,hy,ny,c,hc,le⟩ := phase_unit (S := S) (D := D) h sub miss u
  refine ⟨y,hy,ny,c,hc,?_⟩
  conv_lhs => rw [eq,speed_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact (mul_le_mul_of_nonneg_left le pos.le).trans_eq (by ring)

end BabaiDiameter.Motion
