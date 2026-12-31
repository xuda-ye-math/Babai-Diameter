import BabaiDiameter.LogLog.QuantumSequentialEffects

/-! Weighted entropy of a positive matrix. The second-moment bound is
used before drawing the next sign, with no division by a zero weight. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I : Type} [Fintype I] [DecidableEq I] {X Y Z T : Matrix I I ℂ}

def weight (X : Matrix I I ℂ) : ℝ := X.trace.re
def normalized (X : Matrix I I ℂ) := (weight X)⁻¹ • X
def cost (X : Matrix I I ℂ) := weight X * entropy (normalized X)

omit [DecidableEq I] in
theorem weight_add (X Y : Matrix I I ℂ) : weight (X+Y) = weight X + weight Y := by
  rw [weight,trace_add,Complex.add_re]
  rfl

omit [DecidableEq I] in
theorem weight_nonneg (p : X.PosSemidef) : 0 ≤ weight X :=
  (Complex.nonneg_iff.mp p.trace_nonneg).1

omit [DecidableEq I] in
theorem weight_zero (p : X.PosSemidef) (z : weight X = 0) : X = 0 := by
  apply p.trace_eq_zero_iff.mp
  exact Complex.ext z (Complex.nonneg_iff.mp p.trace_nonneg).2.symm

omit [DecidableEq I] in
theorem normalized_state (p : X.PosSemidef) (h : 0 < weight X) : State (normalized X) := by
  have e : X.trace = (weight X:ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp p.trace_nonneg).2.symm
  refine ⟨p.smul (inv_pos.mpr h).le,?_⟩
  rw [normalized,trace_smul,Complex.real_smul,e,Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')

omit [DecidableEq I] in
theorem weighted_trace (p : X.PosSemidef) (T : Matrix I I ℂ) :
    weight X * ((normalized X)*T).trace.re = (X*T).trace.re := by
  have eq : weight X • normalized X = X := by
    rcases (weight_nonneg p).eq_or_lt with h|h
    · rw [← h,zero_smul,weight_zero p h.symm]
    · rw [normalized,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  rw [← smul_eq_mul,← Complex.smul_re,← trace_smul,← Matrix.smul_mul,eq]

omit [DecidableEq I] in
theorem child_support (p : X.PosSemidef) (q : Y.PosSemidef) (eq : X + Y = Z)
    (h : 0 < weight Z) : supported (normalized X) (normalized Z) := by
  intro v hv
  rw [normalized,Matrix.smul_mulVec,smul_eq_zero] at hv
  have k := hv.resolve_left (inv_pos.mpr h).ne'
  have z : star v ⬝ᵥ (X + Y) *ᵥ v = 0 := by rw [eq,k,dotProduct_zero]
  rw [Matrix.add_mulVec,dotProduct_add,add_eq_zero_iff_of_nonneg
    (p.dotProduct_mulVec_nonneg v) (q.dotProduct_mulVec_nonneg v),p.dotProduct_mulVec_zero_iff] at z
  rw [normalized,Matrix.smul_mulVec,z.1,smul_zero]

theorem cost_bounds (p : X.PosSemidef) :
    0 ≤ cost X ∧ cost X ≤ weight X * Real.log (Fintype.card I) := by
  unfold cost
  rcases (weight_nonneg p).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
    exact ⟨le_rfl,le_rfl⟩
  · have s := normalized_state p h
    exact ⟨mul_nonneg h.le s.entropy_nonneg,mul_le_mul_of_nonneg_left s.entropy_le h.le⟩

private theorem moment_le (s : State X) (h : T.opNorm ≤ 1) : (X*(T*T)).trace.re ≤ 1 := by
  rw [trace_mul_comm]
  exact (Complex.re_le_norm _).trans
    ((norm_trace_mul_le_traceNorm (opNorm_mul_le_one h h) _).trans_eq s.traceNorm_eq)

theorem moment (p : X.PosSemidef) (q : Y.PosSemidef) (eq : X + Y = Z)
    (h : T.IsHermitian ∧ T.opNorm ≤ 1) (t : ℝ) :
    2*t*((X*T).trace.re - weight X * (normalized Z * T).trace.re) ≤
    2*(-cost X - (X * cfc Real.log (normalized Z)).trace.re) + t^2 * weight X := by
  rcases (weight_nonneg p).eq_or_lt with hx|hx
  · rw [← hx,weight_zero p hx.symm,cost,weight,Matrix.zero_mul,Matrix.zero_mul,trace_zero]
    simp
  · have hz : 0 < weight Z := by
      rw [← eq,weight_add]
      exact add_pos_of_pos_of_nonneg hx (weight_nonneg q)
    have sx := normalized_state p hx
    have sz := normalized_state (eq ▸ p.add q) hz
    have a := second_moment sx sz (child_support p q eq hz) h.1
      (moment_le sx h.2) (moment_le sz h.2) t
    rw [rel_eq] at a
    rw [← weighted_trace p T,← weighted_trace p (cfc Real.log (normalized Z)),cost]
    linarith only [mul_le_mul_of_nonneg_left a hx.le]

end Sequential
end BabaiDiameter.LogLog.Quantum
