import BabaiDiameter.LogLog.QuantumRoundGrid

/-! The sum of the rounded spectral projections is bounded above by
the scaled state, with a deficit at most twice the identity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J : Type} [Fintype I] [Fintype J] {B : ℕ}

theorem trace_leftMarginal (E : Matrix (I × J) (I × J) ℂ) :
    (leftMarginal E).trace = E.trace := by
  rw [trace,trace,Fintype.sum_prod_type]
  rfl

omit [Fintype I] in
theorem block_left [DecidableEq J] (F : J → Matrix I I ℂ) :
    leftMarginal (blockDiagonal F) = ∑ j, F j := by
  ext i k
  simp only [leftMarginal,of_apply,blockDiagonal_apply_eq,Matrix.sum_apply]

theorem block_projection [DecidableEq J] {F : J → Matrix I I ℂ}
    (proj : ∀ j, IsStarProjection (F j)) : IsStarProjection (blockDiagonal F) := by
  constructor
  · change blockDiagonal F * blockDiagonal F = blockDiagonal F
    rw [← blockDiagonal_mul]
    simp only [fun j => (proj j).mul_self]
  · change (blockDiagonal F)ᴴ = blockDiagonal F
    rw [blockDiagonal_conjTranspose]
    simp only [fun j => (proj j).conjTranspose_eq]

variable [DecidableEq I] {ρ : Matrix I I ℂ} {E : Matrix (I × Fin B) (I × Fin B) ℂ}

theorem rounded_bounds (s : State ρ) (bp : 0 < B)
    {t : Fin B → ℝ} (grid : ∀ j, (j.val:ℝ)+1 ≤ B*t j ∧ (B:ℝ)*t j ≤ j.val+2) :
    (∑ j, spectralCut ρ (t j)) ≤ (B:ℝ) • ρ ∧
    (B:ℝ) • ρ ≤ (∑ j, spectralCut ρ (t j)) + (2:ℝ) • (1:Matrix I I ℂ) := by
  let p := s.1.isHermitian
  have h := p.isDiagonalization
  have z := h.posSemidef_iff.mp s.1
  have b := (h.le_smul_one_iff (c:=1)).mp (by rw [one_smul]; exact s.le_one)
  have f := Matrix.IsDiagonalization.sum (A:=fun j => spectralCut ρ (t j))
    (d:=fun j i => above (t j) (p.eigenvalues i)) h.1 Finset.univ
    (fun j _ => h.cfc (above (t j)))
  have l := h.smul B
  have c := f.add (isDiagonalization_smul_one h.1 2)
  constructor
  · rw [Matrix.le_iff,(l.sub f).posSemidef_iff]
    exact fun i => sub_nonneg.mpr (rounded_count bp grid (z i) (b i)).1
  · rw [Matrix.le_iff,(c.sub l).posSemidef_iff]
    exact fun i => sub_nonneg.mpr (rounded_count bp grid (z i) (b i)).2

theorem projection_left_trace (proj : IsStarProjection E) :
    (leftMarginal E).trace.re = (E.rank:ℝ) := by
  rw [trace_leftMarginal,proj.trace_eq_rank,Complex.natCast_re]

theorem rounded_rank (s : State ρ) (proj : IsStarProjection E)
    (low : leftMarginal E ≤ (B:ℝ) • ρ)
    (high : (B:ℝ) • ρ ≤ leftMarginal E + (2:ℝ) • (1:Matrix I I ℂ)) :
    B ≤ E.rank + 2*Fintype.card I ∧ E.rank ≤ B := by
  have a := re_trace_le_re_trace low
  have b := re_trace_le_re_trace high
  simp only [RCLike.re_to_complex,trace_add,trace_smul,Complex.add_re,
    Complex.smul_re,smul_eq_mul,s.re,mul_one,projection_left_trace proj] at a b
  rw [Matrix.trace_one,Complex.natCast_re] at b
  exact_mod_cast And.intro b a

end BabaiDiameter.LogLog.Quantum
