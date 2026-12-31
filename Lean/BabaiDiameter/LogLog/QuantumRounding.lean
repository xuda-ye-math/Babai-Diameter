import BabaiDiameter.LogLog.QuantumRoundBounds

/-! Block amplification with a common almost invariant projection. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {B : ℕ}
  {ρ L : Matrix I I ℂ}

omit [Fintype I] [DecidableEq I] in
theorem copies_block (B : ℕ) (L : Matrix I I ℂ) :
    copies B L = blockDiagonal (fun _ : Fin B => L) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [copies,kronecker_apply,Matrix.one_apply,blockDiagonal_apply,mul_ite,mul_one,mul_zero]

theorem frobenius_comm (ρ : Matrix I I ℂ) (hl : L ∈ unitaryGroup I ℂ) :
    (ρ * L - L * ρ).frobeniusNorm ≤ (L * ρ * Lᴴ - ρ).traceNorm := by
  have co : Lᴴ * Lᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hl
  have e : L * Lᴴ = 1 := mem_unitaryGroup_iff.mp hl
  rw [← frobeniusNorm_mul_coisometry _ co,Matrix.sub_mul,Matrix.mul_assoc ρ,e,
    Matrix.mul_one,frobeniusNorm_sub_comm]
  exact frobeniusNorm_le_traceNorm _

variable [Nonempty I]

theorem rounded_comm (p : ρ.IsHermitian) (bp : 0 < B) {t : ℝ}
    (gap : ∀ i, 1 / (20*(B:ℝ)*Fintype.card I) ≤ |p.eigenvalues i - t|)
    (hl : L ∈ unitaryGroup I ℂ) :
    (spectralCut ρ t * L - L * spectralCut ρ t).opNorm ≤
      20*(B:ℝ)*Fintype.card I * (L*ρ*Lᴴ - ρ).traceNorm := by
  have h := (cut_intertwiner p p (by positivity) gap L).trans (frobenius_comm ρ hl)
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at h
  exact (opNorm_le_frobeniusNorm _).trans h

theorem rounding (ρ : Matrix I I ℂ) (state : State ρ) (B : ℕ) (bp : 0 < B) :
    ∃ E : Matrix (I × Fin B) (I × Fin B) ℂ,
      IsStarProjection E ∧ leftMarginal E ≤ (B:ℝ) • ρ ∧
      B ≤ E.rank + 2*Fintype.card I ∧ E.rank ≤ B ∧
      ∀ L : Matrix I I ℂ, L ∈ unitaryGroup I ℂ →
        (E * copies B L - copies B L * E).opNorm ≤
          20*(B:ℝ)*Fintype.card I * (L*ρ*Lᴴ-ρ).traceNorm := by
  let p := state.1.isHermitian
  obtain ⟨t,grid,gap⟩ := rounding_grid p.eigenvalues bp
  let F (j : Fin B) := spectralCut ρ (t j)
  have proj : IsStarProjection (blockDiagonal F) := block_projection (fun j => cut_projection p (t j))
  have sides := rounded_bounds state bp grid
  rw [← block_left (F:=F)] at sides
  obtain ⟨a,b⟩ := rounded_rank state proj sides.1 sides.2
  refine ⟨blockDiagonal F,proj,sides.1,a,b,?_⟩
  intro L hl
  rw [copies_block,← blockDiagonal_mul,← blockDiagonal_mul,← blockDiagonal_sub]
  apply opNorm_blockDiagonal_le (mul_nonneg (by positivity) (traceNorm_nonneg _))
  exact fun j => rounded_comm p bp (gap j) hl

end BabaiDiameter.LogLog.Quantum
