import BabaiDiameter.Characters.Space
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Existence of nonzero characters on an elementary abelian group. -/
set_option autoImplicit false
namespace BabaiDiameter.Characters
open scoped IsMulCommutative
open Module
variable {A : Type*} [Group A] [IsMulCommutative A] [Nontrivial A]

theorem form {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {x : W} (h : x ≠ 0) :
    ∃ f : W → F, f x = 1 ∧ ∀ a b, f (a+b) = f a + f b := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one F h
  exact ⟨f,hf,map_add f⟩

theorem nonzero (p : ℕ) [Fact p.Prime] (torsion : ∀ x : A, x^p = 1) :
    space A (AlgebraicClosure (ZMod p)) ≠ ⊥ := by
  let K := AlgebraicClosure (ZMod p)
  have killed (x : Additive A) : p • x = 0 := by
    apply Additive.toMul.injective
    change (Additive.toMul x)^p = 1
    exact torsion _
  let : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule killed
  obtain ⟨x,nx⟩ := exists_ne (0 : Additive A)
  obtain ⟨f,hf,add⟩ := form (F:=ZMod p) nx
  let g := fun a : A => algebraMap (ZMod p) K (f (Additive.ofMul a))
  apply (space A K).ne_bot_iff.mpr
  refine ⟨g,?_,?_⟩
  · intro a b
    change algebraMap (ZMod p) K (f (Additive.ofMul a + Additive.ofMul b)) = g a + g b
    rw [add,map_add]
  · intro eq
    have k : algebraMap (ZMod p) K (f x) = 0 := congrFun eq x.toMul
    rw [hf,map_one] at k
    exact one_ne_zero k

end BabaiDiameter.Characters
