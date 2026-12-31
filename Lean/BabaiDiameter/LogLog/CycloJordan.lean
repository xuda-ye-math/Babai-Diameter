import BabaiDiameter.LogLog.CycloBlock

/-! Binomial expansion and the value of a polynomial on a nilpotent block. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {d h c : ℕ} {A : Module.End ℂ E} {w : E} {z : ℂ} {P : ℂ[X]}

theorem binomial_sequence (N : Module.End ℂ E) (z : ℂ) (v : E →ₗ[ℂ] ℂ) (w : E) (i : ℕ) :
    v (((N + z • 1)^i) w) = ∑ k ∈ range (i+1),
      (i.choose k:ℂ) * z^(i-k) * v ((N^k) w) := by
  rw [((Commute.one_right N).smul_right z).add_pow,LinearMap.sum_apply,map_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [smul_pow,one_pow,mul_apply_eq_comp,natCast_apply_eq_smul,LinearMap.smul_apply,
    one_apply_eq_self,map_nsmul,map_smul,smul_eq_mul,nsmul_eq_mul]
  ring

def jordan (A : Module.End ℂ E) (v : E →ₗ[ℂ] ℂ) (w : E) (z : ℂ) (d : ℕ) : ℂ[X] :=
  block z d (fun k => v (((A - z • 1)^k) w))

theorem jordan_sequence (v : E →ₗ[ℂ] ℂ) (hz : 1 ≤ orderOf z)
    (gen : ((A - z • 1)^d) w = 0) (i : ℕ) :
    z^i * (jordan A v w z d).eval (i:ℂ) = v ((A^i) w) := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [root_norm z hz]; norm_num)
  rw [jordan,block_sequence nz]
  · rw [← binomial_sequence,sub_add_cancel]
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm,pow_add,mul_apply_eq_comp,gen,map_zero,map_zero]

theorem peak_value (gen : ((A - z • 1)^h) w = 0)
    (congr : (X-C z)^h ∣ P - C (c:ℂ) * (X-C z)^(h-1)) :
    (aeval A P) w = (c:ℂ) • (((A - z • 1)^(h-1)) w) := by
  obtain ⟨Q,hQ⟩ := congr
  have e : (aeval A (P - C (c:ℂ) * (X-C z)^(h-1))) w = 0 := by
    rw [hQ,mul_comm,map_mul,mul_apply_eq_comp,map_pow,map_sub,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,gen,map_zero]
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_mul,mul_apply_eq_comp,map_pow,map_sub,
    aeval_X,aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,one_apply_eq_self] at e
  exact e

theorem peak_norm (v : E →ₗ[ℂ] ℂ) (hz : 1 ≤ orderOf z) (hh : 1 ≤ h)
    (gen : ((A - z • 1)^h) w = 0)
    (congr : (X-C z)^h ∣ P - C (c:ℂ) * (X-C z)^(h-1)) :
    ‖v ((aeval A P) w)‖ = c * (↑(h-1).factorial:ℝ) * ‖(jordan A v w z h).coeff (h-1)‖ := by
  rw [peak_value gen congr,map_smul,smul_eq_mul,norm_mul,Complex.norm_natCast,
    jordan,block_coeff z hh,norm_div,norm_div,norm_pow,root_norm z hz,one_pow,div_one,
    Complex.norm_natCast]
  have fp : (0:ℝ) < (h-1).factorial := by positivity
  field_simp

end BabaiDiameter.LogLog.Cyclo
