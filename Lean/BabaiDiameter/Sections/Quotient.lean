import BabaiDiameter.Sections.Projection
import BabaiDiameter.Sections.Normal

/-! The quotient by a normal subgroup is the complementary product. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {T : I → Type*} [∀ i, Group (T i)] {J K : Set I}

theorem extend_injective : Function.Injective (extend (T:=T) J) :=
  Function.LeftInverse.injective (f:=extend (T:=T) J) (g:=project T J) project_extend

noncomputable def identify (T : I → Type*) [∀ i, Group (T i)] (J : Set I) :
    (∀ i : J, T i) ≃* block T J :=
  (MonoidHom.ofInjective extend_injective).trans (MulEquiv.subgroupCongr range)

theorem identify_apply (x : ∀ i : J, T i) :
    (identify T J x).val = extend J x := rfl

noncomputable def quotient {N : Subgroup (∀ i, T i)} [N.Normal] (h : N = block T J) :
    ((∀ i, T i) ⧸ N) ≃* (∀ i : (Jᶜ : Set I), T i) :=
  (QuotientGroup.quotientMulEquivOfEq
    (show N = (project T Jᶜ).ker by rw [kernel,compl_compl,h])).trans
    (QuotientGroup.quotientKerEquivOfSurjective (project T Jᶜ) project_onto)

theorem quotient_mk {N : Subgroup (∀ i, T i)} [N.Normal] (h : N = block T J)
    (x : ∀ i, T i) :
    quotient h (QuotientGroup.mk' N x) = project T Jᶜ x := rfl

theorem split [Finite I] [∀ i, IsSimpleGroup (T i)]
    (na : ∀ i, ¬ IsMulCommutative (T i)) {f : (∀ i, T i) →* H} (onto : Function.Surjective f) :
    ∃ J : Set I, f.ker = block T J ∧
      ∃ e : H ≃* (∀ i : (Jᶜ : Set I), T i), ∀ x, e (f x) = project T Jᶜ x := by
  have k := normal (N:=f.ker) na
  let φ := QuotientGroup.quotientKerEquivOfSurjective f onto
  refine ⟨_,k,φ.symm.trans (quotient k),?_⟩
  intro x
  change quotient k (φ.symm (φ (QuotientGroup.mk' f.ker x))) = _
  rw [φ.symm_apply_apply,quotient_mk]

end BabaiDiameter.Sections
