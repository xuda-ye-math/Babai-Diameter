import BabaiDiameter.Spectral.Rank
import BabaiDiameter.Smoothing.Resolvent

/-! Spectral projections maximize trace among projections of their rank.
This transfers a mass bound from the original to the smoothed moment. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped ComplexOrder MatrixOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {A P : Matrix I I ℂ}

theorem cut_upper_pos (p : A.IsHermitian) (t : ℝ) :
    ((A - t • (1 : Matrix I I ℂ)) * spectralCut A t).PosSemidef := by
  have z : (cfc (fun x : ℝ => (x-t)*above t x) A).PosSemidef := by
    apply p.posSemidef_cfc
    intro i
    unfold above
    split
    · next high => exact mul_nonneg (sub_nonneg.mpr high.le) zero_le_one
    rw [mul_zero]
  rwa [p.cfc_mul,p.cfc_sub,p.cfc_id,p.cfc_const] at z

theorem cut_lower_pos (p : A.IsHermitian) (t : ℝ) :
    ((t • (1 : Matrix I I ℂ) - A) * (1 - spectralCut A t)).PosSemidef := by
  have z : (cfc (fun x : ℝ => (t-x)*(1-above t x)) A).PosSemidef := by
    apply p.posSemidef_cfc
    intro i
    unfold above
    split
    · rw [sub_self,mul_zero]
    next high => rw [sub_zero,mul_one]; exact sub_nonneg.mpr (le_of_not_gt high)
  rwa [p.cfc_mul,p.cfc_sub,p.cfc_sub,p.cfc_id,p.cfc_one,p.cfc_const] at z

theorem cut_optimal (p : A.IsHermitian) (t : ℝ) (q : IsStarProjection P)
    (eq : P.trace = (spectralCut A t).trace) : hs A P ≤ hs A (spectralCut A t) := by
  have hi := (cut_upper_pos p t).re_trace_mul_nonneg q.one_sub.posSemidef
  have lo := (cut_lower_pos p t).re_trace_mul_nonneg q.posSemidef
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,
    trace_sub,trace_smul,RCLike.re_to_complex,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,eq] at hi lo
  rw [hs,hs,p.eq]
  linarith only [hi,lo]

theorem cut_complement (p : A.PosSemidef) {t : ℝ} (tp : 0 ≤ t) :
    ((1-spectralCut A t) * A * (1-spectralCut A t)).opNorm ≤ t := by
  have pr := (cut_projection p.isHermitian t).one_sub
  have pos := p.mul_mul_conjTranspose_same (1 - spectralCut A t)
  rw [pr.conjTranspose_eq] at pos
  apply (pos.opNorm_le_iff_le_smul_one tp).mpr
  rw [Matrix.le_iff]
  have h := p.isHermitian
  have z : (cfc (fun x : ℝ => t - (1-above t x)*x*(1-above t x)) A).PosSemidef := by
    apply h.posSemidef_cfc
    intro i
    unfold above
    split
    · simpa using tp
    next high => simpa using sub_nonneg.mpr (le_of_not_gt high)
  rwa [h.cfc_sub,h.cfc_mul,h.cfc_mul,h.cfc_sub,h.cfc_id,h.cfc_one,h.cfc_const] at z

theorem cut_mass {G : Type*} [Group G] [Fintype G] (U : UnitaryAction G I)
    (μ : Law G) {l : ℝ} (hl : 1 < l) (p : (U.resolvent μ hl A).IsHermitian) (t : ℝ) :
    let V := U.resolvent μ hl A
    hs V (spectralCut V t) ≤ hs A (spectralCut V t) := by
  let V := U.resolvent μ hl A
  let E := spectralCut V t
  have le : hs (U.average μ V) E ≤ hs V E := by
    rw [U.average_hs]
    apply μ.ex_le_const
    intro g
    rw [U.turn_dual]
    exact cut_optimal p t ((cut_projection p t).isometry_conj (U.iso _)) (U.turn_trace _ _)
  change hs V E ≤ hs A E
  rw [U.resolvent_eq μ hl A E]
  change hs V E ≤ l * hs V E - (l-1) * hs (U.average μ V) E
  linarith only [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hl.le)]

end BabaiDiameter
