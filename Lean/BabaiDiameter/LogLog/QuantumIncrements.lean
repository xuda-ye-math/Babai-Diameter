import BabaiDiameter.LogLog.QuantumRegisters

/-! At one position the prefix is extended on the left and the suffix
on the right. Adjoining the latter reverses the product order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι]
  {X : Z → Matrix ι ι ℂ} {ν : Law (Matrix ι ι ℂ)} (μ : Law Z)
  (unit : ∀ z, X z ∈ unitaryGroup ι ℂ)
  (supp : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)

include supp in
theorem bar_support :
    ∀ U ∈ (ν.map fun V => Vᴴᵀ).support, U ∈ unitaryGroup ι ℂ := by
  intro U h
  obtain ⟨V,hv,rfl⟩ := Law.mem_support_map.mp h
  exact transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem (supp V hv))

end BabaiDiameter.LogLog.Quantum
