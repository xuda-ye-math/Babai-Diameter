import BabaiDiameter.LogLog.QuantumChoi

/-! A pure initial register has zero entropy. Entrywise conjugation and
adjunction preserve the entropy of a Choi ensemble. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι : Type*} [Fintype ι] {A U : Matrix ι ι ℂ}

theorem pure_bar (U : Matrix ι ι ℂ) : pure Uᴴᵀ = (pure U)ᵀ := by
  ext i j
  simp only [transpose_apply,pure_apply,conjTranspose_apply,star_star]
  rw [mul_comm (star _)]

theorem choi_bar (ν : Law (Matrix ι ι ℂ)) :
    choi (ν.map fun U => Uᴴᵀ) = (choi ν)ᵀ := by
  rw [choi_eq,mean_map]
  simp only [mean,choi,transpose_sum,transpose_smul,pure_bar]

variable [DecidableEq ι]

theorem entropy_transpose (h : A.IsHermitian) : entropy Aᵀ = entropy A := by
  rw [entropy_eq_sum h.isDiagonalization.transpose,entropy_eq_sum h.isDiagonalization]

variable [Nonempty ι]

variable {ν : Law (Matrix ι ι ℂ)} (supp : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)
include supp

theorem entropy_bar : entropy (choi (ν.map fun U => Uᴴᵀ)) = entropy (choi ν) := by
  rw [choi_bar,entropy_transpose (choi_state supp).1.isHermitian]

end BabaiDiameter.LogLog.Quantum
