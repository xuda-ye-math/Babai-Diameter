import BabaiDiameter.LogLog.CycleLogJensen

/-! Lower log-determinant bound for a compression of a cyclic operator. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

theorem log_compression {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (uni : A ∈ unitaryGroup I ℂ)
    {m : ℕ} (mp : 0 < m) (period : A^m = 1)
    (q : ℕ → ℝ) (c : ℕ → ℂ) {lo hi : ℝ} (lp : 0 < lo)
    (spec : ∀ ζ : ℂ, ζ^m = 1 → ∃ y : ℝ, lo ≤ y ∧ y ≤ hi ∧
      (∑ i ∈ Finset.range m, (q i:ℂ)*ζ^i) = (y:ℂ) ∧
      (∑ i ∈ Finset.range m, c i*ζ^i) = (Real.log y:ℂ))
    (P : Matrix I J ℂ) (iso : Pᴴ*P = 1) :
    let C := ∑ i ∈ Finset.range m, q i • A^i
    let D := Pᴴ*C*P
    lo • (1:Matrix J J ℂ) ≤ D ∧ D ≤ hi • (1:Matrix J J ℂ) ∧
      (∑ i ∈ Finset.range m, (c i * Matrix.trace (Pᴴ*A^i*P)).re) ≤ Real.log (Matrix.det D).re := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  obtain ⟨V,hv,z,diag⟩ := Cycle.diagonalize uni
  choose y low high value logVal using fun j => spec (z j) (Cycle.roots hv diag period j)
  have dc := Cycle.polynomial hv diag (fun i => (q i:ℂ)) value
  simp only [Complex.coe_smul] at dc
  have db := Cycle.polynomial hv diag c (y:=fun i => Real.log (y i)) logVal
  obtain ⟨l,h,t⟩ := Cycle.compressed dc db lp low high iso
  refine ⟨l,h,?_⟩
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    Complex.re_sum,trace_smul,smul_eq_mul] using t

end BabaiDiameter.LogLog.Quantum
