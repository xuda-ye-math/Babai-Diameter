import BabaiDiameter.LogLog.ShiftSpaceFixedRead

/-! Integer combinations of short words and the two directions of the zero test. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed.Model
open ShiftSpace Finset
variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}
  {C : Model d k} {A B : Mat k} {f g : M →+ M} {L K : ℕ} {δ ε : ℝ}

theorem Read.translate (h : C.Read L A f) (t : FreeGroup I) (ht : K + len t ≤ L) :
    C.Read K (C.T t * A) ((d.a t).comp f) := by
  intro x χ u w hu hw
  have lt : len (u * t) ≤ C.r + L := (len_mul _ _).trans (by omega)
  rw [C.probe_mul, h x χ _ _ lt hw, d.act, d.comm t u, AddMonoidHom.comp_apply]

theorem Bound.translate (h : C.Bound L A δ) (t : FreeGroup I) (ht : K + len t ≤ L) :
    C.Bound K (C.T t * A) δ := by
  intro x χ u w hu hw
  rw [C.probe_mul]
  exact h x χ _ _ ((len_mul _ _).trans (by omega)) hw

theorem Read.add (ha : C.Read L A f) (hb : C.Read L B g) : C.Read L (A + B) (f + g) := by
  intro x χ u w hu hw
  rw [map_add, map_add, ha _ _ _ _ hu hw, hb _ _ _ _ hu hw, AddMonoidHom.add_apply,
    map_add, map_add, map_add]

theorem Read.sub (ha : C.Read L A f) (hb : C.Read L B g) : C.Read L (A - B) (f - g) := by
  intro x χ u w hu hw
  rw [map_sub, map_sub, ha _ _ _ _ hu hw, hb _ _ _ _ hu hw, AddMonoidHom.sub_apply,
    map_sub, map_sub, map_sub]

theorem Bound.add (ha : C.Bound L A δ) (hb : C.Bound L B ε) : C.Bound L (A + B) (δ + ε) := by
  intro x χ u w hu hw
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (ha _ _ _ _ hu hw) (hb _ _ _ _ hu hw))

theorem Bound.sub (ha : C.Bound L A δ) (hb : C.Bound L B ε) : C.Bound L (A - B) (δ + ε) := by
  intro x χ u w hu hw
  rw [map_sub]
  exact (abs_sub _ _).trans (add_le_add (ha _ _ _ _ hu hw) (hb _ _ _ _ hu hw))

variable {J : Type} (C : Model d k) (S : Finset J) (c : J → ℤ) (w : J → FreeGroup I)
  (support : ∀ j ∈ S, len (w j) ≤ 2 * d.Z ^ 77)
include support

theorem read_sum :
    C.Read (d.Z ^ 77) (∑ j ∈ S, c j • C.T (w j)) (∑ j ∈ S, c j • d.a (w j)) := by
  intro x χ u v hu hv
  rw [map_sum, map_sum, AddMonoidHom.finsetSum_apply, map_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_zsmul, map_zsmul, (C.word _ (support j hj)).1 x χ u v hu hv,
    AddMonoidHom.zsmul_apply, map_zsmul, map_zsmul, map_zsmul]

theorem bound_sum :
    C.Bound (d.Z ^ 77) (∑ j ∈ S, c j • C.T (w j)) ((∑ j ∈ S, ‖c j‖) * d.ρ) := by
  intro x χ u v hu hv
  rw [map_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [map_zsmul, zsmul_eq_mul, abs_mul, Int.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((C.word _ (support j hj)).2 x χ u v hu hv) (abs_nonneg _)

theorem zero_sum (cost : (∑ j ∈ S, ‖c j‖) * d.ρ < 1)
    (zero : ∀ x ∈ d.X₀, ∑ j ∈ S, c j • d.a (w j) x = 0) :
    ∑ j ∈ S, c j • C.T (w j) = 0 := by
  apply (C.read_sum S c w support).vanish (C.bound_sum S c w support) cost
  intro x hx
  rw [AddMonoidHom.finsetSum_apply]
  simpa only [AddMonoidHom.zsmul_apply] using zero x hx

end BabaiDiameter.LogLog.Fixed.Model
