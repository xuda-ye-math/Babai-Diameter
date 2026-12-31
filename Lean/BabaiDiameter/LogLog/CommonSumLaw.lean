import BabaiDiameter.LogLog.QuantumSupplyOrdered

/-! Ordered products of later unitaries commute with earlier letters up to
the sum of the individual errors. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.Common
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker Classical
variable {I Z : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {μ : Fin n → _root_.Law Z} {A : Fin n → Z → Matrix I I ℂ}
  {X : Fin n → Fin k → Matrix I I ℂ} {ε : ℝ}

def law (μ : Fin n → _root_.Law Z) (A : Fin n → Z → Matrix I I ℂ) :
    List (Fin n) → _root_.Law (Matrix I I ℂ)
  | [] => _root_.Law.pure 1
  | j :: js => push (A j) (μ j) (law μ A js)

theorem unitary (unit : ∀ i z, A i z ∈ unitaryGroup I ℂ) (js : List (Fin n)) :
    ∀ U ∈ (law μ A js).support, U ∈ unitaryGroup I ℂ := by
  induction js with
  | nil =>
    intro U h
    rw [law,Law.support_pure,Finset.mem_singleton] at h
    exact h.symm ▸ (unitaryGroup I ℂ).one_mem
  | cons j js ih =>
    rw [law]
    exact push_unitary _ (unit j) ih

theorem error (unit : ∀ i z, A i z ∈ unitaryGroup I ℂ)
    (order : ∀ i j, i < j → ∀ a, ∀ z ∈ (μ j).support,
      (A j z*X i a-X i a*A j z).opNorm ≤ ε) (i : Fin n) (a : Fin k)
    (js : List (Fin n)) (after : ∀ j ∈ js, i < j) :
    ∀ U ∈ (law μ A js).support, (U*X i a-X i a*U).opNorm ≤ (js.length:ℝ)*ε := by
  induction js with
  | nil =>
    intro U h
    rw [law,Law.support_pure,Finset.mem_singleton] at h
    simp [h,opNorm_zero]
  | cons j js ih =>
    intro U h
    rw [law] at h
    obtain ⟨z,hz,h⟩ := Law.mem_support_bind.mp h
    obtain ⟨V,hv,rfl⟩ := Law.mem_support_map.mp h
    rw [List.forall_mem_cons] at after
    have first := order i j after.1 a z hz
    have rest := ih after.2 V hv
    rw [opNorm_sub_comm] at first rest
    rw [opNorm_sub_comm,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact commutator_mul (unit j z) (unitary unit js V hv) first rest

end BabaiDiameter.LogLog.Quantum.Common
