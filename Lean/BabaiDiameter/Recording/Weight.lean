import BabaiDiameter.Density.Entropy

/-! Expected storage cost of the extra edge symbols. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Finset Vtlean.NonVN Real
variable {A E B : Type*} [Fintype A] [Fintype E] [Fintype B] [Nonempty A]

noncomputable def symbol : Option A → ℝ
  | none => 1
  | some _ => (Fintype.card A:ℝ)⁻¹

noncomputable def cost (w : B × (E → Option A)) : ℝ := ∏ i, symbol (w.2 i)

theorem positive (x : Option A) : 0 < symbol x := by
  cases x <;> simp only [symbol] <;> positivity

omit [Fintype B] in
theorem cost_pos (w : B × (E → Option A)) : 0 < cost w :=
  prod_pos fun _ _ => positive _

theorem symbol_sum : (∑ x : Option A, symbol x) = 2 := by
  rw [Fintype.sum_option]
  simp only [symbol,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by positivity)]
  norm_num

theorem total [DecidableEq E] :
    (∑ w : B × (E → Option A), cost w) = Fintype.card B * (2:ℝ)^Fintype.card E := by
  rw [Fintype.sum_prod_type]
  unfold cost
  simp only [← Fintype.prod_sum (fun (_ : E) (x : Option A) => symbol x),symbol_sum,
    prod_const,card_univ,sum_const,nsmul_eq_mul]


end BabaiDiameter.Recording
