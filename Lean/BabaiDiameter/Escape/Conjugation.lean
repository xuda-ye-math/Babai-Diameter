import BabaiDiameter.Escape.Matrix

/-! A central quotient acts on the linear span of the covering matrices.
There is no absolute irreducibility assumption. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Submodule Matrix Module
variable {H K I : Type*} [Group H] [Field K] [Fintype I] [DecidableEq I]
  (ρ : H →* Matrix I I K)

noncomputable def space := span K (Set.range ρ)

theorem on_space (x : H) {A : Matrix I I K} (h : A ∈ space ρ) :
    ρ x * A * ρ x⁻¹ ∈ space ρ := by
  unfold space at *
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y,rfl⟩ := hy
    rw [← map_mul,← map_mul]
    exact subset_span (Set.mem_range_self _)
  | zero => simp
  | add A B _ _ ha hb =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact add_mem ha hb
  | smul c A _ ha =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact Submodule.smul_mem _ _ ha

noncomputable def conjugator : H →* Module.End K (space ρ) where
  toFun x :=
    { toFun := fun A => ⟨ρ x * A.val * ρ x⁻¹, on_space ρ x A.property⟩
      map_add' := by
        intro A B
        apply Subtype.ext
        simp only [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro c A
        apply Subtype.ext
        simp only [Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change ρ 1 * A.val * ρ (1:H)⁻¹ = A.val
    rw [inv_one,map_one,Matrix.one_mul,Matrix.mul_one]
  map_mul' := by
    intro x y
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change ρ (x*y) * A.val * ρ (x*y)⁻¹ = ρ x * (ρ y * A.val * ρ y⁻¹) * ρ x⁻¹
    simp only [map_mul,_root_.mul_inv_rev,Matrix.mul_assoc]

theorem conjugator_apply (x : H) (A : space ρ) :
    ((conjugator ρ x) A).val = ρ x * A.val * ρ x⁻¹ := rfl

theorem central (x : H) :
    x ∈ (conjugator ρ).ker ↔ ∀ y, ρ (x*y*x⁻¹) = ρ y := by
  constructor
  · intro hx y
    let a : space ρ := ⟨ρ y,subset_span (Set.mem_range_self _)⟩
    rw [map_mul,map_mul,← show ((conjugator ρ x) a).val = ρ x * ρ y * ρ x⁻¹ from rfl,
      MonoidHom.mem_ker.mp hx]
    rfl
  · intro eq
    apply MonoidHom.mem_ker.mpr
    apply LinearMap.ext
    rintro ⟨A,hA⟩
    apply Subtype.ext
    change ρ x * A * ρ x⁻¹ = A
    unfold space at hA
    induction hA using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y,rfl⟩ := hy
      rw [← map_mul,← map_mul,eq]
    | zero => simp
    | add A B _ _ ha hb => rw [Matrix.mul_add,Matrix.add_mul,ha,hb]
    | smul c A _ ha => rw [Matrix.mul_smul,Matrix.smul_mul,ha]

end BabaiDiameter.Escape
