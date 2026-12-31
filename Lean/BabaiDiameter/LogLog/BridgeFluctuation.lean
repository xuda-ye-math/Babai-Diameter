import BabaiDiameter.LogLog.BridgeShift

/-! Pointwise conditional variance bound with two centered corrections.
Every comparison uses the same conditioned mean map. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Split

variable {d : ℕ} (c : Split) (s : Region d) (x : E d)

/-- Mean at the midpoint obtained by replacing both draws by their means. -/
def base := s.mean c.t (c.middle x (s.mean c.r x))

/-- The change depending only on the Gaussian draw. -/
def noise_part (v : E d) :=
  s.mean c.t (c.middle x (s.mean c.r x) + c.l • v) - c.base s x

/-- The centering term depending only on the sampled endpoint. -/
def start_part (z y : E d) :=
  c.l • (s.mean c.t (c.middle x y) - c.base s x) -
    c.h • (s.mean c.t (c.middle x y) - z)

theorem noise_part_L2 : MemLp (fun p => c.noise_part s x p.2) 2 (c.draws s x) := by
  have := c.probability s x
  exact (s.shift_L2 ((memLp_const (c.middle x (s.mean c.r x))).add
    ((c.noise_L2 s x).const_smul c.l)) c.tp).sub (memLp_const _)

theorem start_part_L2 (z : E d) : MemLp (fun p => c.start_part s x z p.1) 2 (c.draws s x) := by
  have := c.probability s x
  have i := s.shift_L2 (c.middle_L2 s x) c.tp
  exact ((i.sub (memLp_const (c.base s x))).const_smul c.l).sub
    ((i.sub (memLp_const z)).const_smul c.h)

theorem centered_L2 : MemLp (fun p => p.1 - s.mean c.r x) 2 (c.draws s x) :=
  (s.centered_L2 c.rp x).comp_fst _

theorem start_int (z : E d) :
    Integrable (fun p => ⟪c.start_part s x z p.1,p.2⟫) (c.draws s x) :=
  int_inner (c.start_part_L2 s x z) (c.noise_L2 s x)

theorem noise_int :
    Integrable (fun p => ⟪c.noise_part s x p.2,p.1-s.mean c.r x⟫) (c.draws s x) :=
  int_inner (c.noise_part_L2 s x) (c.centered_L2 s x)

theorem start_zero (z : E d) :
    (∫ p, ⟪c.start_part s x z p.1,p.2⟫ ∂c.draws s x) = 0 := by
  have := s.probability c.rp x
  rw [draws,integral_prod _ (c.start_int s x z)]
  simp_rw [integral_inner IsGaussian.integrable_fun_id,integral_id_stdGaussian,inner_zero_right]
  exact integral_zero _ _

theorem noise_zero :
    (∫ p, ⟪c.noise_part s x p.2,p.1-s.mean c.r x⟫ ∂c.draws s x) = 0 := by
  have := s.probability c.rp x
  have i : Integrable (fun y => y - s.mean c.r x) (s.law c.r x) :=
    (s.int c.rp x).sub (integrable_const _)
  have z : (∫ y, y-s.mean c.r x ∂s.law c.r x) = 0 := by
    rw [integral_sub (s.int c.rp x) (integrable_const _)]
    simp [Region.mean]
  rw [draws,integral_prod_symm _ (c.noise_int s x)]
  simp_rw [integral_inner i,z,inner_zero_right]
  exact integral_zero _ _

theorem centered_jump (y : E d) :
    c.middle x y - c.middle x (s.mean c.r x) = c.w • (y-s.mean c.r x) := by
  unfold middle
  module

theorem start_bound (y v : E d) :
    ⟪c.future s x (y,v) - c.base s x, c.w • (y-s.mean c.r x)⟫ ≤
      c.w^2 * ‖y-s.mean c.r x‖^2 + c.w * ⟪c.noise_part s x v,y-s.mean c.r x⟫ := by
  let b := s.mean c.t (c.middle x (s.mean c.r x) + c.l • v)
  have g : ‖c.future s x (y,v)-b‖ ≤ c.w * ‖y-s.mean c.r x‖ := by
    refine (s.contraction c.tp _ _).trans ?_
    dsimp only [jump]
    rw [add_sub_add_right_eq_sub,c.centered_jump s x,norm_smul,Real.norm_of_nonneg c.wp.le]
  have k := (real_inner_le_norm (c.future s x (y,v)-b) (y-s.mean c.r x)).trans
    (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  rw [real_inner_smul_right,inner_sub_left]
  rw [inner_sub_left] at k
  change _ ≤ _ + c.w * ⟪b - c.base s x,y-s.mean c.r x⟫
  rw [inner_sub_left b]
  linarith only [mul_le_mul_of_nonneg_left k c.wp.le]

theorem alignment (y v : E d) :
    0 ≤ ⟪c.future s x (y,v) - s.mean c.t (c.middle x y),v⟫ := by
  have h := (sq_nonneg _).trans (s.firm c.tp (c.jump x (y,v)) (c.middle x y))
  rw [show c.jump x (y,v) - c.middle x y = c.l • v from add_sub_cancel_left _ _,
    real_inner_smul_right] at h
  exact nonneg_of_mul_nonneg_right h c.lp

theorem noise_bound (y v z : E d) :
    ⟪c.future s x (y,v) - c.base s x, c.l • v⟫ ≤
      c.h * ⟪c.future s x (y,v)-z,v⟫ + ⟪c.start_part s x z y,v⟫ := by
  have j := mul_le_mul_of_nonneg_right c.le (c.alignment s x y v)
  unfold start_part
  simp only [inner_sub_left,real_inner_smul_left,real_inner_smul_right] at j ⊢
  linarith only [j]

theorem fluctuation (p : E d × E d) (z : E d) :
    ‖c.future s x p - c.base s x‖^2 - c.h * ⟪c.future s x p-z,p.2⟫ ≤
      c.w^2 * ‖p.1-s.mean c.r x‖^2 +
      c.w * ⟪c.noise_part s x p.2,p.1-s.mean c.r x⟫ + ⟪c.start_part s x z p.1,p.2⟫ := by
  obtain ⟨y,v⟩ := p
  have h := s.firm c.tp (c.jump x (y,v)) (c.middle x (s.mean c.r x))
  have k : c.jump x (y,v) - c.middle x (s.mean c.r x) =
      c.w • (y-s.mean c.r x) + c.l • v := by
    rw [← c.centered_jump s x y]
    change c.middle x y + c.l • v - _ = _
    abel
  rw [k,inner_add_right] at h
  change ‖c.future s x (y,v) - c.base s x‖^2 - c.h * ⟪c.future s x (y,v)-z,v⟫ ≤
      c.w^2 * ‖y-s.mean c.r x‖^2 +
      c.w * ⟪c.noise_part s x v,y-s.mean c.r x⟫ + ⟪c.start_part s x z y,v⟫
  have u := h.trans (add_le_add (c.start_bound s x y v) (c.noise_bound s x y v z))
  simp only [future,base] at u ⊢
  linarith only [u]

end Split

end BabaiDiameter.LogLog.Bridge
