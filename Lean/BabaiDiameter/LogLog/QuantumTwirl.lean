import BabaiDiameter.LogLog.QuantumWeighted

/-! The averaging operation on tests is dual to averaging the conjugate
states with inverse rotations. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ Z : Type*} [DecidableEq κ]

def hat (U : Matrix ι ι ℂ) : Matrix (κ × ι) (κ × ι) ℂ := (1:Matrix κ κ ℂ) ⊗ₖ U

theorem hat_adjoint (U : Matrix ι ι ℂ) : hat (κ:=κ) Uᴴ = (hat U)ᴴ := by
  rw [hat,hat,conjTranspose_kronecker,conjTranspose_one]

theorem hat_sub (U V : Matrix ι ι ℂ) : hat (κ:=κ) (U - V) = hat U - hat V := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [hat,kronecker_apply,Matrix.sub_apply,mul_sub]

variable [Fintype κ] [Fintype ι]

theorem hat_norm (U : Matrix ι ι ℂ) : (hat (κ:=κ) U).opNorm ≤ U.opNorm :=
  opNorm_one_kronecker_le U

theorem hat_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (h : U ∈ unitaryGroup ι ℂ) :
    hat U ∈ unitaryGroup (κ × ι) ℂ :=
  kron_unitary (unitaryGroup κ ℂ).one_mem h

variable [Fintype Z] (ζ : Law Z)

def twirl (A : Z → Matrix ι ι ℂ) (Q : Matrix (κ × ι) (κ × ι) ℂ) :
    Matrix (κ × ι) (κ × ι) ℂ := avg ζ (fun z => hat (A z) * Q * (hat (A z))ᴴ)

theorem twirl_pair (A : Z → Matrix ι ι ℂ) (Q Ω : Matrix (κ × ι) (κ × ι) ℂ) :
    trace (twirl ζ A Q * Ω) = trace (Q * twirl ζ (fun z => (A z)ᴴ) Ω) := by
  simp only [twirl,avg,hat_adjoint,conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (hat (A z))]
  simp only [Matrix.mul_assoc]

variable [DecidableEq ι] {A : Z → Matrix ι ι ℂ}
  (unit : ∀ z, A z ∈ unitaryGroup ι ℂ)
  {Q Ω : Matrix (κ × ι) (κ × ι) ℂ}
include unit

theorem twirl_trace (Q : Matrix (κ × ι) (κ × ι) ℂ) :
    trace (twirl ζ A Q) = trace Q := by
  have t (z : Z) : trace (hat (A z) * Q * (hat (A z))ᴴ) = trace Q := by
    rw [trace_mul_cycle,show (hat (κ:=κ) (A z))ᴴ * hat (A z) = 1 from
      mem_unitaryGroup_iff'.mp (hat_unitary (unit z)),Matrix.one_mul]
  simp only [twirl,avg,trace_sum,trace_smul,t,← Finset.sum_smul,ζ.sum_mass,one_smul]

theorem twirl_state (h : State Ω) : State (twirl ζ A Ω) :=
  State.avg ζ fun z => h.conj (hat_unitary (unit z))

theorem twirl_le {c : ℝ} (ub : Q ≤ c • 1) : twirl ζ A Q ≤ c • 1 := by
  have b (z : Z) : hat (A z) * Q * (hat (A z))ᴴ ≤ c • 1 := by
    apply (mul_mul_conjTranspose_le ub _).trans_eq
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show hat (κ:=κ) (A z) * (hat (A z))ᴴ = 1 from
        mem_unitaryGroup_iff.mp (hat_unitary (unit z))]
  refine (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    smul_le_smul_of_nonneg_left (b z) (ζ.mass_nonneg z)).trans_eq ?_
  rw [← Finset.sum_smul,ζ.sum_mass,one_smul]

theorem twirl_effect (p : 0 ≤ Q) (ub : Q ≤ 1) :
    0 ≤ twirl ζ A Q ∧ twirl ζ A Q ≤ 1 := by
  refine ⟨?_,?_⟩
  · apply Finset.sum_nonneg
    exact fun z _ => smul_nonneg (ζ.mass_nonneg z)
      ((nonneg_iff_posSemidef.mp p).mul_mul_conjTranspose_same _).nonneg
  · simpa only [one_smul] using twirl_le ζ unit (Q:=Q) (c:=1)
      (by simpa only [one_smul] using ub)

theorem twirl_cut [Nonempty ι] {η : ℝ}
    (k2 : 2 ≤ (Fintype.card κ:ℝ)) (h : State Ω)
    (ub : Ω ≤ (Fintype.card ι:ℝ)⁻¹ • 1) (hη : 0 ≤ η)
    (small : entropy (twirl ζ (fun z => (A z)ᴴ) Ω) - log (Fintype.card ι) ≤
      η * log (Fintype.card κ)) :
    ∃ Q : Matrix (κ × ι) (κ × ι) ℂ, 0 ≤ Q ∧ Q ≤ 1 ∧
      (twirl ζ A Q).trace.re ≤ (Fintype.card ι:ℝ) * Real.sqrt (Fintype.card κ) ∧
      1 - 2*η ≤ (twirl ζ A Q * Ω).trace.re := by
  have adj (z : Z) : (A z)ᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem (unit z)
  obtain ⟨Q,p,b,t,m⟩ := spectral_cut k2 (twirl_state ζ adj h) (twirl_le ζ adj ub) hη small
  exact ⟨Q,p,b,by rwa [twirl_trace ζ unit],by rwa [twirl_pair]⟩

end BabaiDiameter.LogLog.Quantum
