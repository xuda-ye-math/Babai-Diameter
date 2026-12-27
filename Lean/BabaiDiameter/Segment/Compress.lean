import BabaiDiameter.Segment.Raw

/-! Truncating a segment and removing the principal spectral subspace. -/
set_option autoImplicit false
namespace BabaiDiameter.CutData
open Matrix Real Radial
open scoped ComplexOrder
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

noncomputable def trimmed (x : Segment G l) := clip (X*√(l*s.value)) c.raw x
noncomputable def compressed (x : Segment G l) := (1-c.E₀) *ᵥ c.trimmed x
noncomputable def block := centered c.law c.compressed

theorem block_zero : mean c.law c.block = 0 := mean_centered _ _

theorem trimmed_error :
    Radial.energy c.law (fun x => c.raw x - c.trimmed x) ≤ selectionError k * (l*s.value) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have xp := h.critical.regime.positive
  have b : 10^6 ≤ X^2 * selectionError k := by
    have h1 := mul_le_mul_of_nonneg_left h.critical.regime.inverse_le_error (sq_nonneg X)
    rw [show X^2*(1/X)=X by field_simp] at h1
    linarith only [h1,h.critical.regime.large]
  apply le_of_mul_le_mul_left _ (show 0 < (X*√(l*s.value))^2 by positivity)
  refine (clip_fourth c.law c.raw (by positivity)).trans (c.raw_fourth.trans ?_)
  rw [mul_pow X,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (l*s.value))]

theorem compressed_error :
    Radial.energy c.law (fun x => c.raw x - c.compressed x) ≤
      2152*selectionError k*(l*s.value) := by
  apply le_trans _ ((add_le_add c.trimmed_error c.raw_projection).trans_eq (by ring))
  unfold Radial.energy
  rw [← Law.ex_add]
  apply Law.ex_mono
  intro x
  simp only [compressed,trimmed,clip]
  split
  · rw [mulVec_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sub_mulVec,one_mulVec,sub_sub_cancel,sub_self,l2Norm_zero]
    simp

theorem block_error :
    Radial.energy c.law (fun x => c.raw x - c.block x) ≤
      2152*selectionError k*(l*s.value) :=
  (uncentered_loss _ _ _ c.raw_mean).trans c.compressed_error

theorem full_error :
    Radial.energy c.law (fun x => c.full x - c.block x) ≤
      4768*selectionError k*(l*s.value) := by
  exact (energy_diff c.law c.full c.raw c.block).trans (by
    linarith only [c.raw_difference,c.block_error])

theorem block_upper : Radial.energy c.law c.block ≤ l*s.value := by
  refine (energy_centered_le _ _).trans (le_trans ?_ c.raw_le)
  refine le_trans (clip_test c.law c.raw (X*√(l*s.value)) (1-c.E₀)) ?_
  exact c.law.ex_mono fun x =>
    pow_le_pow_left₀ (l2Norm_nonneg _) (c.projection₀.one_sub.l2Norm_mulVec_le _) _

theorem block_lower (tiny : selectionError k ≤ 1/10^20) :
    3/5*(l*s.value) ≤ Radial.energy c.law c.block := by
  have nn := mul_nonneg (zero_lt_one.trans c.large).le s.value_nonneg
  linarith only [c.raw_lower tiny,c.block_error,mul_le_mul_of_nonneg_right tiny nn,nn,
    energy_near c.law c.raw c.block]

theorem block_norm (x : Segment G l) : l2Norm (c.block x) ≤ 2*(X*√(l*s.value)) := by
  have xp := h.critical.regime.positive
  have h1 (y : Segment G l) : l2Norm (c.compressed y) ≤ X*√(l*s.value) :=
    (c.projection₀.one_sub.l2Norm_mulVec_le _).trans (clip_bound _ (by positivity) y)
  exact centered_bound _ _ h1 _

theorem block_direction (u : G → ℂ) :
    (c.law.ex fun x => Radial.dot u (c.block x)^2) ≤
      9*(l*s.value)/r * l2Norm u^2 := by
  have lp := zero_lt_one.trans c.large
  have first := directional c.law c.first_positive.isHermitian
    c.projection₀.one_sub.isHermitian (by positivity) c.raw_test u
  apply (scalar_centered_le c.law c.compressed u).trans
  refine le_trans ?_ (first.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right c.complement (sq_nonneg (l2Norm u)))
      (by positivity)).trans_eq (by ring)))
  apply c.law.ex_mono
  intro x
  simp only [compressed,trimmed,clip]
  split
  · rw [mulVec_zero]
    simp only [Radial.dot,dotProduct_zero,Complex.zero_re,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact sq_nonneg _
  · exact le_rfl

end BabaiDiameter.CutData
