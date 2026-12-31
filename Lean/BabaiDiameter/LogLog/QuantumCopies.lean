import BabaiDiameter.LogLog.QuantumCopiesBasis

/-! Rounding a state to a projection in a direct sum of copies. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Replicas

variable {ι : Type} [Fintype ι] {N d : ℕ}

omit [Fintype ι] in
theorem layer (X : Matrix ι ι ℂ) (b : ι → ℕ) (i j : ι) (p : Fin N) :
    (∑ q : Fin N, (entries N b (i,p)-entries N b (j,q))^2 *
      ‖liftMat N X (i,p) (j,q)‖^2) =
      (bit (b i) p-bit (b j) p)^2 * ‖X i j‖^2 := by
  rw [sum_eq_single_of_mem p (mem_univ p)]
  · simp [entries,liftMat]
  intro q _ e
  simp [liftMat,Ne.symm e]

variable [DecidableEq ι] {V : Matrix ι ι ℂ} {b : ι → ℕ}
  {P : Matrix (ι × Fin N) (ι × Fin N) ℂ}

theorem lifted_comm (pd : P.IsDiagonalization (liftMat N V) (entries N b))
    (cap : ∀ i, b i ≤ N) (U : Matrix ι ι ℂ) :
    (P*liftMat N U-liftMat N U*P).frobeniusNorm^2 =
      ∑ i, ∑ j, |(b i:ℝ)-b j| * ‖(Vᴴ*U*V) i j‖^2 := by
  rw [Band.comm_formula pd,lift_conj,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type,layer]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← Finset.sum_mul,bit_diff (cap i) (cap j)]

end Replicas

open Replicas in
theorem copies {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (st : State ρ) {N d : ℕ} (rank : ρ.rank ≤ d) (nd : d < N) :
    ∃ P : Matrix (ι × Fin N) (ι × Fin N) ℂ, IsStarProjection P ∧
      N ≤ P.rank+d ∧ P.rank ≤ N ∧ ∀ U : Matrix ι ι ℂ, U ∈ unitaryGroup ι ℂ →
      let V := U ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)
      ‖(P.rank:ℂ)⁻¹ * trace (P*V) - trace (ρ*U)‖ ≤ 2*(d:ℝ)/N ∧
      (P*V-V*P).frobeniusNorm^2 ≤ 2*(d:ℝ) +
        2*(N:ℝ)*(CFC.sqrt ρ*U-U*CFC.sqrt ρ).frobeniusNorm := by
  let W := st.1.isHermitian.eigenvectors
  let a := st.1.isHermitian.eigenvalues
  have da : ρ.IsDiagonalization W a := st.1.isHermitian.isDiagonalization
  have nn := da.posSemidef_iff.mp st.1
  have total : ∑ i, a i = 1 := by rw [← da.re_trace_eq,RCLike.re_to_complex,st.re]
  rw [da.rank_eq] at rank
  obtain ⟨b,cap,low,le,hi⟩ := floor_counts a nn total rank N
  obtain ⟨P,proj,pd,r⟩ := build da.1 cap
  rw [r] at le hi
  refine ⟨P,proj,le,hi,?_⟩
  intro U hu
  have hw : Wᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem da.1
  have hx : Wᴴ*U*W ∈ unitaryGroup ι ℂ :=
    (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem hw hu) da.1
  constructor
  · rw [lifted_trace pd cap,coord_trace da]
    exact (trace_difference hx a b P.rank).trans (normalized total r low le hi nd)
  rw [lifted_comm pd cap]
  apply weights hx nn total r low le (frobeniusNorm_nonneg _)
  have eq : CFC.sqrt ρ = cfc Real.sqrt ρ := st.1.sqrt_eq_cfc
  rw [eq,Band.comm_formula (da.cfc Real.sqrt)]

end BabaiDiameter.LogLog.Quantum
