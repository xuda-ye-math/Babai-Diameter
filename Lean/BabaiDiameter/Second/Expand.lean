import BabaiDiameter.Compare.Back

/-! Expanding translated coefficients into averages over the multiplying group elements. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {σ ν : Law G}

omit [Fintype G] in
theorem cx_convolve (σ τ : Law G) (f : G → ℂ) :
    cx (convolve σ τ) f = cx σ (fun u => cx τ (fun v => f (u*v))) := by
  simp only [convolve,cx_bind,cx_map]

end BabaiDiameter.Testing
