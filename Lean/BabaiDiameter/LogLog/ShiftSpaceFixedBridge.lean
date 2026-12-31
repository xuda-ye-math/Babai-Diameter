import BabaiDiameter.LogLog.ShiftSpaceFixedDifferences

/-! Equality and nonvanishing pass back through the image of the projection. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed.Peak

variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}
  {C : Model d k} (h : Peak C)
  {c c' : List (FreeGroup I)} {u u' : FreeGroup I} {A : Module.End ℂ h.space}

theorem matrix_eval (eq : (c.map h.R).sum * (h.R u - 1) = A) (x : Vec k) :
    Cyclo.complexify k (h.matrix c u) x = (A (h.Jc.rangeRestrict x)).val := by
  rw [← eq, mul_apply_eq_comp, h.sum_R, LinearMap.sub_apply, one_apply_eq_self,
    Submodule.coe_sub, h.val_R, matrix, map_mul, map_mul, map_sub, map_one, map_list_sum,
    List.map_map, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
  rfl

theorem matrix_ne (ne : A ≠ 0) (eq : (c.map h.R).sum * (h.R u - 1) = A) : h.matrix c u ≠ 0 := by
  intro zero
  apply ne
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := y.property
  have e : h.Jc.rangeRestrict x = y := Subtype.ext hx
  apply Subtype.ext
  rw [← e, ← h.matrix_eval eq, zero, map_zero]
  rfl

theorem matrix_eq (eq : (c.map h.R).sum * (h.R u - 1) = A)
    (eq' : (c'.map h.R).sum * (h.R u' - 1) = A) : h.matrix c u = h.matrix c' u' := by
  apply complex_injective
  apply LinearMap.ext
  intro x
  rw [h.matrix_eval eq, h.matrix_eval eq']

end BabaiDiameter.LogLog.Fixed.Peak
