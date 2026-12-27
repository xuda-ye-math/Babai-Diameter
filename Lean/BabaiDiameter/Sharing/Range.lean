import BabaiDiameter.Sharing.Cost

/-! Normal subgroups in a normal subproduct are again normal in the whole product. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
variable [Finite ι] [∀ i, IsSimpleGroup (T i)]
  [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem range_eq : δ.range = block T (support δ.range) := Sections.normal na

theorem normal_image (A : Subgroup G) [A.Normal] : (A.map δ).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ z
  let J := support δ.range
  let y := extend J (project T J z)
  have ym : y ∈ δ.range := by
    rw [range_eq na]
    exact (identify T J (project T J z)).2
  obtain ⟨w,hw⟩ := ym
  refine ⟨w*x*w⁻¹,Subgroup.Normal.conj_mem _ hx w,?_⟩
  rw [map_mul,map_mul,map_inv,hw]
  funext i
  by_cases t : i ∈ J
  · have a : y i = z i := extend_inside _ t
    simp only [Pi.mul_apply,Pi.inv_apply,a]
  have b : δ x i = 1 := by_contra fun ne => t ⟨δ x,⟨x,rfl⟩,ne⟩
  simp [b]

theorem map_eq (A : Subgroup G) [A.Normal] : A.map δ = block T (support (A.map δ)) := by
  have := normal_image (δ:=δ) na A
  exact Sections.normal na

theorem lifts (sub : S ⊆ support δ.range) (y : ∀ i : S, T i) :
    ∃ x, δ x = extend S y := by
  show extend S y ∈ δ.range
  rw [range_eq na]
  exact Sections.mono sub (identify T S y).2

theorem projects (sub : S ⊆ support δ.range) :
    Function.Surjective ((project T S).comp δ) := by
  intro z
  obtain ⟨x,t⟩ := lifts (δ:=δ) na sub z
  exact ⟨x,show project T S (δ x) = z by rw [t,project_extend]⟩

end BabaiDiameter.Sharing
