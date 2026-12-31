import BabaiDiameter.LogLog.QuantumVectorsProject

/-! The support of the state on both sides of a matrix gives a small
subspace for the vectors, up to the prescribed commutator error. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace PhaseVectors

variable {G I : Type} {d m : ℝ} {j J : ℕ}

variable [Fintype I] [DecidableEq I] {ρ P R U : Matrix I I ℂ}

theorem rank_square (hp : IsStarProjection P) :
    ((Pᵀ ⊗ₖ P).rank:ℝ) = (P.rank:ℝ)^2 := by
  rw [← Complex.natCast_re,← (hp.transpose.kronecker hp).trace_eq_rank,
    trace_kronecker,trace_transpose,hp.trace_eq_rank,← sq,← Nat.cast_pow,
    Complex.natCast_re,Nat.cast_pow]

omit [DecidableEq I] in
theorem project_support (left : P*R = R) (right : R*P = R) :
    (Pᵀ ⊗ₖ P)*project R = project R := by
  rw [← column_gram,← Matrix.mul_assoc,column_action,left,right]

theorem project_deficit (hp : IsStarProjection P) (left : P*R = R) (right : R*P = R)
    (unit : R.frobeniusNorm = 1) (hu : U ∈ unitaryGroup I ℂ) :
    (project (U*R)-(Pᵀ ⊗ₖ P)*project (U*R)).traceNorm ≤ (R*U-U*R).frobeniusNorm := by
  have h : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  have total := (frobeniusNorm_isometry_mul h R).trans unit
  apply (project_left total _).trans
  rw [column_action,Matrix.mul_assoc _ _ P,Matrix.mul_assoc U R P,right,← column_sub,column_norm]
  have eq : U*R-P*(U*R) = (1-P)*(U*R-R*U) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc _ R U,
      Matrix.sub_mul,Matrix.one_mul,left,sub_self,Matrix.zero_mul,sub_zero]
  rw [eq,frobeniusNorm_sub_comm (R*U)]
  exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (frobeniusNorm_nonneg _) hp.one_sub.opNorm_le_one)

theorem project_unit (st : State ρ) (hu : U ∈ unitaryGroup I ℂ) :
    State (project (U*CFC.sqrt ρ)) := by
  have h : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  exact project_state ((frobeniusNorm_isometry_mul h _).trans (Stationary.root_norm st))

theorem compressed (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d) {μ : Law G}
    (A : G → Matrix I I ℂ) (uni : ∀ x, A x ∈ unitaryGroup I ℂ)
    {ε : ℝ} (leak : ∀ x ∈ μ.support,
      (CFC.sqrt ρ*A x-A x*CFC.sqrt ρ).frobeniusNorm ≤ ε) :
    let Ω := mean μ (fun x => project (A x*CFC.sqrt ρ))
    ∃ F B : Matrix (I × I) (I × I) ℂ, State B ∧ IsStarProjection F ∧ F*B = B ∧
      (F.rank:ℝ) ≤ (2*d)^2 ∧ (Ω-B).traceNorm ≤ 4*ε := by
  obtain ⟨P,hp,rp,left⟩ := Cluster.support_root st
  let R := ρ.sqrt
  have pr : P*R = R := left
  have right := congrArg Matrix.conjTranspose pr
  unfold R at right
  rw [conjTranspose_mul,hp.isHermitian.eq,conjTranspose_sqrt] at right
  let F := Pᵀ ⊗ₖ P
  have hf : IsStarProjection F := hp.transpose.kronecker hp
  have h := project_support pr right
  let X (x : G) := project (A x*R)
  have unit : R.frobeniusNorm = 1 := Stationary.root_norm st
  have s := project_state unit
  have sx (x : G) : State (X x) := project_unit st (uni x)
  let B := fun x => Plateau.fill F (project R) (X x)
  refine ⟨F,mean μ B,State.mean μ (fun x _ => Plateau.fill_state hf s (sx x)),hf,?_,?_,?_⟩
  · unfold mean B
    simp only [Matrix.mul_sum,Matrix.mul_smul,Plateau.fill_support hf h]
  · unfold F
    rw [rank_square hp,rp]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) rank 2
  apply mean_distance
  intro x hx
  rw [traceNorm_sub_comm]
  exact Plateau.fill_close hf s (sx x)
    ((project_deficit hp pr right unit (uni x)).trans (leak x hx))

end PhaseVectors
end BabaiDiameter.LogLog.Quantum
