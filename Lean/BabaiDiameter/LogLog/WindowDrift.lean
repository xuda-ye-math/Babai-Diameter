import BabaiDiameter.LogLog.WindowTrial

/-! A single constrained minimum working at all subsequent walk lengths. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real Matrix
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

include s in
theorem middle_pos : 1/X ≤ middle X j :=
  (center_bounds h.reg (Nat.succ_le_succ s.cap.le)).1.trans
    (h.middle_bounds s.cap.le).2.1

noncomputable def center : G → ℝ :=
  (ballMinimum_exists s.stepLaw v ((div_nonneg zero_le_one h.reg.positive.le : (0:ℝ) ≤ 1/X).trans s.middle_pos)).choose

noncomputable def vector := v+s.center
noncomputable def value := s.objective s.center

theorem optimum : BallMinimum s.stepLaw v (middle X j) s.center :=
  (ballMinimum_exists s.stepLaw v ((div_nonneg zero_le_one h.reg.positive.le : (0:ℝ) ≤ 1/X).trans s.middle_pos)).choose_spec

theorem center_small : l2Norm s.center ≤ l2Norm v / 4 := by
  have le := (h.middle_bounds s.cap.le).2.2
  exact le_trans s.optimum.mem
    ((mul_le_mul_of_nonneg_right le (l2Norm_nonneg v)).trans_eq (by ring))

theorem minimize : s.value ≤ s.objective s.trial := s.optimum.minimal _ s.trial_middle

theorem value_nonneg : 0 ≤ s.value := stepEnergy_nonneg _ _

variable (small : selectionError k ≤ 1/100)
include small

theorem value_lower : h.pair i j m / 3 ≤ s.value := by
  have le : (1-selectionError k) * h.pair i j m ≤ stepWeight k X m * s.value :=
    s.lower s.optimum.mem
  linarith only [le,s.pair_positive,
    mul_le_mul_of_nonneg_right small s.pair_positive.le,
    mul_le_mul_of_nonneg_right (h.reg.stepWeight_upper s.weight_index.le) s.value_nonneg]

theorem value_positive : 0 < s.value :=
  (div_pos s.pair_positive (by norm_num)).trans_le (s.value_lower small)

theorem trial_upper : s.objective s.trial ≤ 2 * h.pair i j m := by
  have le : 0 ≤ s.objective s.trial := s.value_nonneg.trans s.minimize
  apply (le_mul_of_one_le_left le (stepWeight_min k X m)).trans
  exact (s.upper (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith) s.pair_positive.le)

theorem value_upper : s.value ≤ 2 * h.pair i j m :=
  s.minimize.trans (s.trial_upper small)

theorem next_upper : h.pair i (j+1) m ≤ 4 * s.value := by
  apply (s.next_bound (by linarith)).trans
  linarith only [s.value_lower small,mul_le_mul_of_nonneg_right small s.pair_positive.le,
    s.pair_positive]

theorem gap : s.objective s.trial - s.value ≤ 33 * selectionError k * s.value := by
  have le : (1-selectionError k) * h.pair i j m ≤ stepWeight k X m * s.value :=
    s.lower s.optimum.mem
  apply (le_mul_of_one_le_left (sub_nonneg.mpr s.minimize) (stepWeight_min k X m)).trans
  linarith only [s.upper (by linarith),le,mul_le_mul_of_nonneg_left
    (s.value_lower small) h.reg.error_pos.le]

theorem change : stepEnergy s.stepLaw (s.trial-s.center) ≤ 33 * selectionError k * s.value :=
  (s.optimum.cost_change s.step_symmetric s.trial_middle).trans (s.gap small)

theorem relative_gap : s.objective s.trial - s.value ≤ s.value :=
  (s.gap small).trans (mul_le_of_le_one_left s.value_nonneg (by linarith))

theorem value_scale : s.value ≤ 2 * h.b :=
  (s.value_upper small).trans (mul_le_mul_of_nonneg_left
    (h.pair_bounds s.depth s.cap.le).2 (by norm_num))

end BabaiDiameter.LogLog.Window.Run.Selected

/-! A quantitative multiplier bound and the resulting small mean displacement. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real Matrix
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

theorem norm_positive (h : Run k X S v R A r) : 0 < l2Norm v :=
  (by norm_num : (0:ℝ)<1/2).trans_le h.near

theorem radial :
    ∃ t : ℝ, 0 ≤ t ∧ (2:ℝ) • bias s.stepLaw s.vector = t • s.center ∧
      (0 < t → l2Norm s.center = middle X j * l2Norm v) :=
  s.optimum.multiplier s.step_symmetric
    (mul_pos ((one_div_pos.mpr h.reg.positive).trans_le s.middle_pos) (norm_positive h))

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
    l2Norm v ^ 2 ≤ 2 * X^3 * (s.center ⬝ᵥ (s.center-s.trial)) := by
  have xp := h.reg.positive
  have sat := s.radial.choose_spec.2.2 hp
  have low : 1/X*l2Norm v ≤ l2Norm s.center := by
    rw [sat]
    exact mul_le_mul_of_nonneg_right s.middle_pos (norm_positive h).le
  have lower : 1/(2*X^2) * l2Norm v ≤ l2Norm s.center - l2Norm s.trial := by
    rw [sat,middle_gap]
    have h' : l2Norm s.trial ≤ width X (j+1) * l2Norm v := s.trial_mem
    linarith only [h']
  have p := mul_le_mul low lower (by have := (norm_positive h); positivity) (l2Norm_nonneg _)
  have eq : 1/X*l2Norm v * (1/(2*X^2)*l2Norm v) = l2Norm v^2 / (2 * X^3) := by field_simp
  rw [eq] at p
  rw [mul_comm,← div_le_iff₀ (by positivity),dotProduct_sub,dotProduct_self_eq_l2Norm_sq]
  linarith only [p,dotProduct_le_l2Norm_mul s.center s.trial]

variable (small : selectionError k ≤ 1/100)
include small

theorem multiplier_bound : s.multiplier * l2Norm v ^ 2 ≤ X^3 * s.value := by
  have xp := h.reg.positive
  rcases s.multiplier_nonneg.eq_or_lt with eq|hp
  · rw [← eq,zero_mul]
    exact mul_nonneg (by positivity) s.value_nonneg
  have id := s.variation_eq (s.trial-s.center)
  rw [show s.vector + (s.trial-s.center) = v + s.trial by unfold vector; abel,
      ← neg_sub s.center s.trial,dotProduct_neg] at id
  have change : 2*s.multiplier * (s.center ⬝ᵥ (s.center-s.trial)) ≤ s.value := by
    have le : stepEnergy s.stepLaw (v+s.trial) - s.value ≤ s.value := s.relative_gap small
    linarith only [id,le,stepEnergy_nonneg s.stepLaw (-(s.center-s.trial))]

  linarith only [mul_le_mul_of_nonneg_left (s.radial_gap hp) hp.le,
    mul_le_mul_of_nonneg_left change (by positivity : 0 ≤ X^3)]

theorem root_small : X^3 * √s.value * radiusScale k X ^ 700 ≤ l2Norm v := by
  have xp := h.reg.positive
  have qp := h.radius_exceeds
  have pos := s.value_nonneg
  have q := h.reg.scale_large
  have le := (s.value_scale small).trans (mul_le_mul_of_nonneg_left h.hi (by norm_num))
  apply le_trans _ h.near
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,mul_pow,sq_sqrt pos,← pow_mul,← pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by positivity : 0 ≤ X^(3*2))) (by positivity))
  have d := h.reg.dominates_fixed (m:=3*2) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d
    (by positivity : 0 ≤ 2*(1/radiusScale k X^3000))) (by positivity))
  field_simp
  norm_num
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith only [q] : 8 ≤ radiusScale k X)
    (by positivity : 0 ≤ radiusScale k X ^ 1400))
  rw [← pow_succ']
  exact pow_le_pow_right₀ qp.le (by decide)

theorem drift : l2Norm (bias s.stepLaw s.vector) ≤ √s.value / radiusScale k X ^ 700 := by
  have qp := h.radius_exceeds
  have xp := h.reg.positive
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

end BabaiDiameter.LogLog.Window.Run.Selected
