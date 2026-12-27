import BabaiDiameter.Segment.Compress
import BabaiDiameter.Radial.Hitting

/-! Normalizing each compressed segment and applying the radial hitting estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.CutData
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

noncomputable def sigma := √(Radial.energy c.law c.block)

theorem sigma_sq : c.sigma^2 = Radial.energy c.law c.block :=
  sq_sqrt (Radial.energy_nonneg _ _)

variable (tiny : selectionError k ≤ 1/10^20)
include tiny

theorem sigma_lower : 3/5*(l*s.value) ≤ c.sigma^2 := by rw [c.sigma_sq]; exact c.block_lower tiny

theorem sigma_pos : 0 < c.sigma := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  exact sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (c.block_lower tiny))

theorem normalized :
    Step c.law (fun x => c.sigma⁻¹ • c.block x) (r/16) (4*X) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have xp := h.critical.regime.positive
  have sp := c.sigma_pos tiny
  have rp : 0 < (r:ℝ) := by exact_mod_cast (by linarith [h.rank_min] : 0 < r)
  refine Step.normalize sp c.block_zero c.sigma_sq.symm ?_ ?_
  · intro x
    apply (c.block_norm x).trans
    have t : √(l*s.value) ≤ 2*c.sigma := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
      linarith only [c.sigma_lower tiny,mul_pos lp vp]
    linarith only [mul_le_mul_of_nonneg_left t xp.le]
  · intro u
    apply (c.block_direction u).trans
    have le : 9*(l*s.value) ≤ 16*c.sigma^2 := by
      linarith only [c.sigma_lower tiny,mul_pos lp vp]
    apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right le rp.le)
      (sq_nonneg (l2Norm u)))
    exact le_of_eq (by field_simp)

include h in
omit tiny [IsSimpleGroup G] in
theorem scale_fit {M : ℕ} (hm : (M:ℝ) = X^10) :
    2^16 * ((r:ℝ)/16)^2 * (4*X)^2 ≤ (M:ℝ)/16 := by
  rw [hm]
  have xp := h.critical.regime.positive
  have t : (65536:ℝ) ≤ X^4 :=
    le_trans (by linarith [h.critical.regime.large])
      (le_self_pow₀ h.critical.xpos (by decide : 4 ≠ 0))
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) h.rank_max 2
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg X),
    mul_le_mul_of_nonneg_right t (show 0 ≤ X^6 by positivity)]

abbrev Trial (G : Type*) (l : ℝ) (M : ℕ) := Radial.Path (Segment G l) M

noncomputable def experiment (M : ℕ) := sample c.law M

noncomputable def total {M : ℕ} (x : Trial G l M) := mart c.finish (regularAction G) c.block x

theorem concentration {M : ℕ} (hm : (M:ℝ) = X^10) (q : G → ℂ) :
    (c.experiment M).pr (fun x => l2Norm (c.total x - q) ≤ √((M:ℝ)*l*s.value)/100) ≤
      exp (-((r:ℝ)/1600)) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have sp := c.sigma_pos tiny
  have low : (100000:ℝ) ≤ r := by exact_mod_cast h.rank_min
  have hit := (c.normalized tiny).hitting (by linarith) (by linarith [h.critical.xpos])
    c.finish (regularAction G) (c.sigma⁻¹ • q) M (scale_fit (h:=h) hm)
    (by positivity : (0:ℝ) ≤ M/1600) le_rfl
  rw [show (r:ℝ)/16/100=(r:ℝ)/1600 by ring] at hit
  refine le_trans ((c.experiment M).pr_mono ?_) hit
  intro x hx
  rw [mart_smul,← smul_sub,l2Norm_real_smul,abs_of_pos (inv_pos.mpr sp),mul_pow,
    inv_pow,inv_mul_le_iff₀ (by positivity)]
  have sq := pow_le_pow_left₀ (l2Norm_nonneg _) hx 2
  rw [div_pow,sq_sqrt (by positivity)] at sq
  apply le_trans sq
  linarith only [mul_le_mul_of_nonneg_left (c.sigma_lower tiny) (Nat.cast_nonneg M),
    mul_nonneg (Nat.cast_nonneg M) (mul_pos lp vp).le]

end BabaiDiameter.CutData
