import BabaiDiameter.LogLog.QuantumKet

/-! Choi ensembles and the entropy increment under a random left factor. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ Z : Type*}

def push (X : Z → Matrix ι ι ℂ) (μ : Law Z) (ν : Law (Matrix ι ι ℂ)) [Fintype ι] :
    Law (Matrix ι ι ℂ) := μ.bind fun z => ν.map fun U => X z * U

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Z]
  {A B U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}

theorem kron_unitary (hu : U ∈ unitaryGroup ι ℂ) (hv : V ∈ unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (ι × κ) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul,
    show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hu,
    show V * Vᴴ = 1 from mem_unitaryGroup_iff.mp hv,one_kronecker_one]

theorem State.conj (ha : State A) (hu : U ∈ unitaryGroup ι ℂ) : State (U*A*Uᴴ) := by
  refine ⟨ha.1.mul_mul_conjTranspose_same U,?_⟩
  rw [trace_mul_cycle,show Uᴴ*U = 1 from mem_unitaryGroup_iff'.mp hu,Matrix.one_mul,ha.2]

theorem entropy_conj (ha : State A) (hu : U ∈ unitaryGroup ι ℂ) :
    entropy (U*A*Uᴴ) = entropy A := by
  have d := ha.1.isHermitian.isDiagonalization
  rw [entropy_eq_sum (d.unitary_conj hu),entropy_eq_sum d]

theorem distance_conj (hu : U ∈ unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    (U*A*Uᴴ - U*B*Uᴴ).traceNorm ≤ (A-B).traceNorm := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  have p := opNorm_le_one_of_unitary hu
  refine (traceNorm_mul_le_mul_opNorm _ _).trans ?_
  rw [opNorm_conjTranspose]
  apply (mul_le_of_le_one_right (traceNorm_nonneg _) p).trans
  exact (traceNorm_mul_le_opNorm_mul _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg _) p)

theorem info_conj (μ : Law Z) (ha : State A) {Y : Z → Matrix ι ι ℂ}
    (unit : ∀ z, Y z ∈ unitaryGroup ι ℂ) :
    info μ (fun z => Y z * A * (Y z)ᴴ) =
      entropy (avg μ (fun z => Y z * A * (Y z)ᴴ)) - entropy A := by
  simp only [info,fun z => entropy_conj ha (unit z),Law.ex_const]

theorem choi_left (ν : Law (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    choi (ν.map fun U => X * U) =
      (X ⊗ₖ (1:Matrix ι ι ℂ)) * choi ν * (X ⊗ₖ (1:Matrix ι ι ℂ))ᴴ := by
  rw [choi_eq,choi_eq,mean_map,← mean_conj]
  exact mean_congr ν fun _ _ => pure_left _ _

omit [DecidableEq ι] in
theorem choi_push (X : Z → Matrix ι ι ℂ) (μ : Law Z) (ν : Law (Matrix ι ι ℂ)) :
    choi (push X μ ν) = avg μ (fun z => choi (ν.map fun U => X z * U)) := by
  rw [push,choi_eq,mean_bind,mean_avg]
  rfl

variable {X : Z → Matrix ι ι ℂ} (μ : Law Z) {ν : Law (Matrix ι ι ℂ)}
  (unit : ∀ z, X z ∈ unitaryGroup ι ℂ)
  (supp : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)

omit [Fintype Z] in
theorem push_unitary (unit : ∀ z, X z ∈ unitaryGroup ι ℂ)
    (supp : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ) :
    ∀ U ∈ (push X μ ν).support, U ∈ unitaryGroup ι ℂ := by
  intro U hu
  obtain ⟨z,_,hz⟩ := Law.mem_support_bind.mp hu
  obtain ⟨V,hv,rfl⟩ := Law.mem_support_map.mp hz
  exact (unitaryGroup ι ℂ).mul_mem (unit z) (supp V hv)

variable [Nonempty ι]
include supp

theorem choi_state : State (choi ν) :=
  State.mean ν (fun U h => pure_state (supp U h))

theorem choi_bounds : 0 ≤ entropy (choi ν) ∧ entropy (choi ν) ≤ 2 * log (Fintype.card ι) := by
  have h := choi_state supp
  refine ⟨h.entropy_nonneg,h.entropy_le.trans_eq ?_⟩
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),two_mul]

include unit

omit [Fintype Z] in
theorem choi_conditional (z : Z) : State (choi (ν.map fun U => X z * U)) := by
  rw [choi_left]
  exact (choi_state supp).conj (kron_unitary (unit z) (unitaryGroup ι ℂ).one_mem)

theorem increment :
    info μ (fun z => choi (ν.map fun U => X z * U)) =
      entropy (choi (push X μ ν)) - entropy (choi ν) := by
  have e (z : Z) : entropy (choi (ν.map fun U => X z * U)) = entropy (choi ν) := by
    rw [choi_left]
    exact entropy_conj (choi_state supp) (kron_unitary (unit z) (unitaryGroup ι ℂ).one_mem)
  rw [info,choi_push]
  simp only [e,Law.ex_const]

end BabaiDiameter.LogLog.Quantum
