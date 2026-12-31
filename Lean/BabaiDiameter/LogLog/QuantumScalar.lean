import BabaiDiameter.LogLog.QuantumBasis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A closed-interval integral of the optimized quadratic test.
Only the open interval is needed to compare the tests. At either end,
the kernel condition eliminates every singular contribution. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum

open Real Set MeasureTheory

def entry (a b : ℝ) (c : ℂ) (u : ℝ) : ℝ :=
  a * ((a-b) / weight u a b) * Complex.normSq c

def winner (u a b : ℝ) (c : ℂ) : ℂ := ((a / weight u a b : ℝ) : ℂ) * c

variable {a b u : ℝ} {c : ℂ}

/-- Multiplication by the denominator gives a squared modulus. -/
theorem entry_gap (hw : weight u a b ≠ 0) (c y : ℂ) :
    weight u a b * (a * Complex.normSq c + (1-u) * entry a b c u - piece u a b c y) =
      Complex.normSq ((a:ℂ)*c - (weight u a b:ℂ)*y) := by
  have h : weight u a b * (a * Complex.normSq c + (1-u) * entry a b c u) =
      a^2 * Complex.normSq c := by
    unfold entry
    field_simp
    unfold weight
    ring
  rw [mul_sub, h]
  simp only [piece,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem piece_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ∈ Ioo (0:ℝ) 1) (c y : ℂ) :
    piece u a b c y ≤ a * Complex.normSq c + (1-u) * entry a b c u := by
  have h := mul_nonneg (sub_nonneg.mpr hu.2.le) hb
  rcases ha.eq_or_lt with h0|p
  · subst a
    simp only [piece,weight,entry,mul_zero,zero_mul,add_zero,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg h (Complex.normSq_nonneg _))
  have hp : 0 < weight u a b := add_pos_of_nonneg_of_pos h (mul_pos hu.1 p)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [entry_gap hp.ne']
  exact Complex.normSq_nonneg _

theorem piece_winner (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ∈ Ioo (0:ℝ) 1) (c : ℂ) :
    piece u a b c (winner u a b c) = a * Complex.normSq c + (1-u) * entry a b c u := by
  rcases ha.eq_or_lt with h0|p
  · subst a
    simp [piece,winner,entry]
  have hp : 0 < weight u a b := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hu.2.le) hb) (mul_pos hu.1 p)
  have h := entry_gap hp.ne' c (winner u a b c)
  unfold winner at h
  rw [← mul_assoc (weight u a b:ℂ),← Complex.ofReal_mul,mul_div_cancel₀ _ hp.ne',
    sub_self,Complex.normSq_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')).symm

theorem weight_pos (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) : 0 < weight u a b := by
  rcases hu.1.eq_or_lt with h|h
  · subst u
    simpa [weight] using hb
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hb.le) (mul_pos h ha)

theorem entry_integral (ha : 0 ≤ a) (hb : 0 ≤ b) (s : b = 0 → a = 0 ∨ c = 0) :
    IntervalIntegrable (entry a b c) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, entry a b c u) = a * (log a - log b) * Complex.normSq c := by
  rcases ha.eq_or_lt with h|p
  · subst a
    unfold entry
    simp
  rcases hb.eq_or_lt with h|q
  · have hz := (s h.symm).resolve_left p.ne'
    subst c
    unfold entry
    simp
  have nz : ∀ u ∈ uIcc (0:ℝ) 1, weight u a b ≠ 0 := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ hu => (weight_pos p q hu).ne'
  have i : IntervalIntegrable (fun u => (a-b) / weight u a b) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (show ContinuousOn (fun u => weight u a b) _ from by
      unfold weight; fun_prop) nz
  have val : (∫ u in (0:ℝ)..1, (a-b) / weight u a b) = log a - log b := by
    have der : ∀ u ∈ uIcc (0:ℝ) 1,
        HasDerivAt (fun x => log (weight x a b)) ((a-b) / weight u a b) u := by
      intro u hu
      have h : HasDerivAt (fun x => weight x a b) (a-b) u := by
        unfold weight
        convert (((hasDerivAt_id' u).const_sub 1).mul_const b).add
          ((hasDerivAt_id' u).mul_const a) using 1
        ring
      exact h.log (nz u hu)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der i]
    simp [weight]
  constructor
  · exact (i.const_mul a).mul_const _
  · unfold entry
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,val]

end BabaiDiameter.LogLog.Quantum
