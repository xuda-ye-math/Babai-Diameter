import BabaiDiameter.LogLog.CycloOrder
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! The finite-order conclusion from the conjugate bound. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Polynomial IntermediateField

namespace Cyclo

theorem rat_minpoly {f : ℤ[X]} (mon : f.Monic) (irr : Irreducible f)
    {z : ℂ} (hz : aeval z f = 0) :
    f.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
  minpoly.eq_of_irreducible_of_monic
    ((mon.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp irr)
    ((aeval_map_algebraMap ℚ z f).trans hz) (mon.map _)

theorem primitive_of_bounded {f : ℤ[X]} (mon : f.Monic)
    (all : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ 1) {z : ℂ}
    (hz : aeval z f = 0) (nz : z ≠ 0) : ∃ m : ℕ, 0 < m ∧ IsPrimitiveRoot z m := by
  have integral : IsIntegral ℤ z := ⟨f,mon,hz⟩
  let K := ℚ⟮z⟯
  let _ : NumberField K :=
    { to_charZero := K.charZero, to_finiteDimensional := adjoin.finiteDimensional integral.tower_top }
  let y : K := ⟨z,mem_adjoin_simple_self ℚ z⟩
  have root : aeval y f = 0 := by
    apply (algebraMap K ℂ).injective
    rw [← aeval_algebraMap_apply,map_zero]
    exact hz
  have norm (φ : K →+* ℂ) : ‖φ y‖ ≤ 1 := by
    apply all
    have eq := f.map_aeval_eq_aeval_map (φ:=RingHom.id ℤ) (ψ:=φ) (by ext; simp) y
    simpa only [root,map_zero,Polynomial.map_id] using eq.symm
  obtain ⟨m,hm,one⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ
    (x:=y) (Subtype.coe_ne_coe.mp nz) (coe_isIntegral_iff.mp integral) norm
  exact IsPrimitiveRoot.exists_pos (show z^m = 1 from congrArg (algebraMap K ℂ) one) hm.ne'

end Cyclo

theorem finite_order {D : ℕ} (D2 : 2 ≤ D) (f : ℤ[X]) (mon : f.Monic)
    (irr : Irreducible f) (le : f.natDegree ≤ D)
    (all : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ 1)
    (z : ℂ) (hz : aeval z f = 0) (nz : z ≠ 0) :
    1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2 := by
  obtain ⟨m,pos,prim⟩ := Cyclo.primitive_of_bounded mon all hz nz
  have eq := (cyclotomic_eq_minpoly_rat prim pos).trans (Cyclo.rat_minpoly mon irr hz).symm
  have b := Cyclo.degree_bound m
  rw [eq,mon.natDegree_map] at b
  rw [← prim.eq_orderOf]
  exact ⟨pos,b.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
    ((le_max_right 2 _).trans (max_le D2 le)) 2))⟩

end BabaiDiameter.LogLog
