import BabaiDiameter.Walk.Optimum

/-! A quantitative multiplier bound and the resulting small mean displacement. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow.Selected
open Real Matrix
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

theorem norm_positive (h : FailedWindow k X S v R A r) : 0 < l2Norm v :=
  (mul_pos (zero_lt_one.trans_le h.lower) (pow_pos (exp_pos _) _)).trans_le h.scale_margin

theorem radial :
    ∃ t : ℝ, 0 ≤ t ∧ (2:ℝ) • bias s.stepLaw s.vector = t • s.center ∧
      (0 < t → l2Norm s.center = middleRadius X j * l2Norm v) :=
  s.optimum.multiplier s.step_symmetric
    (mul_pos ((by norm_num : (0:ℝ) < 1/8).trans_le s.middle_pos) (norm_positive h))

noncomputable def multiplier := s.radial.choose

theorem multiplier_nonneg : 0 ≤ s.multiplier := s.radial.choose_spec.1
theorem drift_eq : (2:ℝ) • bias s.stepLaw s.vector = s.multiplier • s.center :=
  s.radial.choose_spec.2.1

theorem variation_eq (u : G → ℝ) :
    stepEnergy s.stepLaw (s.vector+u) =
      s.value - 2*s.multiplier*(s.center ⬝ᵥ u) + stepEnergy s.stepLaw u := by
  have le := congrArg (· ⬝ᵥ u) s.drift_eq
  simp only [smul_dotProduct,smul_eq_mul] at le
  rw [energy_change s.step_symmetric]
  change s.value - _ + _ = _
  linarith only [le]

theorem radial_gap (hp : 0 < s.multiplier) :
    l2Norm v ^ 2 ≤ 16 * X^6 * (s.center ⬝ᵥ (s.center-s.trial)) := by
  have xp := h.critical.regime.positive
  have sat := s.radial.choose_spec.2.2 hp
  have low : 1/8*l2Norm v ≤ l2Norm s.center := by
    rw [sat]
    exact mul_le_mul_of_nonneg_right s.middle_pos (norm_positive h).le
  have lower : 1/(2*X^6) * l2Norm v ≤ l2Norm s.center - l2Norm s.trial := by
    rw [sat,middleRadius_gap]
    have h' : l2Norm s.trial ≤ gridCenter X (j+1) * l2Norm v := s.trial_mem
    linarith only [h']
  have p := mul_le_mul low lower (by have := (norm_positive h); positivity) (l2Norm_nonneg _)
  have eq : 1/8*l2Norm v * (1/(2*X^6)*l2Norm v) = l2Norm v^2 / (16 * X^6) := by ring
  rw [eq] at p
  rw [mul_comm,← div_le_iff₀ (by positivity),dotProduct_sub,dotProduct_self_eq_l2Norm_sq]
  linarith only [p,dotProduct_le_l2Norm_mul s.center s.trial]

variable [IsSimpleGroup G] (small : selectionError k ≤ 1/100)
include small

theorem multiplier_bound : s.multiplier * l2Norm v ^ 2 ≤ X^12 * s.value := by
  have xp := h.critical.regime.positive
  rcases s.multiplier_nonneg.eq_or_lt with eq|hp
  · rw [← eq,zero_mul]
    exact mul_nonneg (by positivity) s.value_nonneg
  have id := s.variation_eq (s.trial-s.center)
  rw [show s.vector + (s.trial-s.center) = v + s.trial by unfold vector; abel,
      ← neg_sub s.center s.trial,dotProduct_neg] at id
  have change : 2*s.multiplier * (s.center ⬝ᵥ (s.center-s.trial)) ≤ s.value := by
    have le : stepEnergy s.stepLaw (v+s.trial) - s.value ≤ s.value := s.relative_gap small
    linarith only [id,le,stepEnergy_nonneg s.stepLaw (-(s.center-s.trial))]
  have large : 8 ≤ X^6 := by
    linarith [h.critical.regime.large,
      le_self_pow₀ h.critical.xpos (by decide : 6 ≠ 0)]
  have e : 8*X^6 ≤ X^12 := by linarith only [mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ X^6)]
  linarith only [mul_le_mul_of_nonneg_left (s.radial_gap hp) hp.le,
    mul_le_mul_of_nonneg_left change (by positivity : 0 ≤ X^6),
    mul_le_mul_of_nonneg_right e s.value_nonneg]

theorem root_scale : √s.value ≤ 2 * R * radiusScale k X ^ 205 := by
  have rp := zero_lt_one.trans_le h.lower
  have qp := h.critical.radius_exceeds
  rw [sqrt_le_iff]
  refine ⟨by positivity, (s.value_scale small).trans ?_⟩
  unfold upperEnergy
  rw [mul_assoc 2,mul_pow]
  linarith only [sq_nonneg (R*radiusScale k X^205)]

theorem root_small : X^12 * √s.value * radiusScale k X ^ 700 ≤ l2Norm v := by
  have reg := h.critical.regime
  have xp := reg.positive
  have qp := h.critical.radius_exceeds
  have rp := zero_lt_one.trans_le h.lower
  have u : 2*X^12 ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (m:=13) (by norm_num))
    rw [pow_succ,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.root_scale small) (by positivity : 0 ≤ X^12))
    (by positivity : 0 ≤ radiusScale k X ^ 700))
  rw [show X^12 * (2 * R * radiusScale k X ^ 205) * radiusScale k X ^ 700 =
      R * ((2*X^12)*radiusScale k X ^ 905) by ring]
  apply le_trans _ h.scale_margin
  apply mul_le_mul_of_nonneg_left _ rp.le
  apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ qp.le (by decide)

theorem drift : l2Norm (bias s.stepLaw s.vector) ≤ √s.value / radiusScale k X ^ 700 := by
  have qp := h.critical.radius_exceeds
  have xp := h.critical.regime.positive
  have tp := s.multiplier_nonneg
  have vp := (norm_positive h)
  have eq := congrArg l2Norm s.drift_eq
  rw [l2Norm_real_smul,l2Norm_real_smul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg tp] at eq
  have dn : l2Norm (bias s.stepLaw s.vector) ≤ s.multiplier * l2Norm v := by
    linarith only [eq,mul_le_mul_of_nonneg_left s.center_small tp,mul_nonneg tp vp.le]
  apply dn.trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ vp
  have sq := sq_sqrt s.value_nonneg
  have up := mul_le_mul_of_nonneg_right (s.multiplier_bound small)
    (by positivity : 0 ≤ radiusScale k X ^ 700)
  have down := mul_le_mul_of_nonneg_right (s.root_small small) (sqrt_nonneg s.value)
  rw [← sq] at up
  linarith only [up,down]

end BabaiDiameter.FailedWindow.Selected
