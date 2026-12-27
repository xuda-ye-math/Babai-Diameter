import BabaiDiameter.Spectral.Gap
import BabaiDiameter.Smoothing.Pairing
import Shared.LinearAlgebra.Projections

/-! Projection onto the part of a Hermitian spectrum strictly above a real cut. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
  {r : ℕ} {F t : ℝ}

noncomputable def above (t x : ℝ) : ℝ := if t < x then 1 else 0
noncomputable def spectralCut (A : Matrix I I ℂ) (t : ℝ) := cfc (above t) A

theorem cut_projection (p : A.IsHermitian) (t : ℝ) : IsStarProjection (spectralCut A t) :=
  p.isProjection_cfc (fun x => t < x)

theorem cut_count (p : A.PosSemidef) (t : ℝ) :
    ((spectralCut A t).rank:ℝ) * t ≤ A.trace.re := by
  have d := p.isHermitian.isDiagonalization
  have nn := d.posSemidef_iff.mp p
  have tr : ∑ i, p.isHermitian.eigenvalues i = A.trace.re := d.re_trace_eq.symm
  rw [spectralCut,(d.cfc _).rank_eq,← tr]
  let U := univ.filter fun i => above t (p.isHermitian.eigenvalues i) ≠ 0
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=U) nn)
  have bound (i : I) (hi : i ∈ U) : t ≤ p.isHermitian.eigenvalues i := by
    have cond := (mem_filter.mp hi).2
    by_contra! lo
    exact cond (ite_eq_right (not_lt.mpr lo.le))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

theorem cut_rank (p : A.PosSemidef) (tr : A.trace.re = F) (fp : 0 < F)
    (rp : 0 < r) (low : 2*F/r ≤ t) : (spectralCut A t).rank < r := by
  have rp' : 0 < (r:ℝ) := Nat.cast_pos.mpr rp
  have tp := (by positivity : 0 < 2*F/(r:ℝ)).trans_le low
  have h := cut_count p t
  rw [tr] at h
  by_contra! no
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr no : (r:ℝ) ≤ _) tp.le
  linarith only [h,le,(div_le_iff₀ rp').mp low,fp]

theorem spectral_threshold {k X : ℝ} (reg : Regime k X) (p : A.PosSemidef)
    (tr : A.trace.re = F) (fp : 0 < F) (rp : 0 < r) (small : (r:ℝ) ≤ X^2) :
    ∃ t : ℝ, 2*F/r ≤ t ∧ t ≤ 3*F/r ∧
      ∀ i, F / X^6 ≤ |p.isHermitian.eigenvalues i - t| := by
  have d := p.isHermitian.isDiagonalization
  exact threshold_grid (d.posSemidef_iff.mp p) (d.re_trace_eq.symm.trans tr)
    fp rp (div_pos fp (pow_pos reg.positive 6)) (reg.cut_room fp rp small)

theorem above_lipschitz {x y t δ : ℝ} (gap : δ ≤ |x-t|) :
    δ * |above t x - above t y| ≤ |x-y| := by
  unfold above
  split_ifs with h k u
  · simp
  · rw [sub_zero,abs_one,mul_one]
    rw [abs_of_pos (sub_pos.mpr h)] at gap
    exact gap.trans ((sub_le_sub_left (le_of_not_gt k) x).trans (le_abs_self _))
  · rw [zero_sub,abs_neg,abs_one,mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))] at gap
    linarith only [gap,u,neg_le_abs (x-y)]
  · simp

end BabaiDiameter
