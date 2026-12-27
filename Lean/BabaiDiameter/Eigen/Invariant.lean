import BabaiDiameter.Mixing.Action
import BabaiDiameter.Linear.Cover

/-! Invariant subspaces and restricted actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : G →* (V ≃ₗ[K] V)) {E U : Submodule K V}

def Invariant (E : Submodule K V) : Prop := ∀ g, Mixing.act ρ g E = E

theorem invariant_of (stable : ∀ g, ∀ v ∈ E, ρ g v ∈ E) : Invariant ρ E := by
  intro g
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact stable g x hx
  · intro y hy
    refine ⟨ρ g⁻¹ y,stable _ _ hy,?_⟩
    change ρ g (ρ g⁻¹ y) = y
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl

theorem Invariant.mem {σ : G →* (V ≃ₗ[K] V)} (h : Invariant σ E)
    (g : G) {v : V} (hv : v ∈ E) : σ g v ∈ E := by
  rw [← h g]
  exact ⟨v,hv,rfl⟩

def onSpace (h : Invariant ρ U) : G →* (U ≃ₗ[K] U) where
  toFun g := (ρ g).ofSubmodules U U (h g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 (x:V) = x
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (g*k) (x:V) = ρ g (ρ k x)
    rw [map_mul]
    rfl

theorem onSpace_apply (h : Invariant ρ U) (g : G) (v : U) :
    (onSpace ρ h g v : V) = ρ g v := rfl

theorem invariant_span (v : V) :
    Invariant ρ (span K (Set.range (fun g => ρ g v))) := by
  apply invariant_of
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    exact subset_span ⟨g*a,by simp only [map_mul,mul_apply_eq_comp]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [map_smul]; exact smul_mem _ _ a

end BabaiDiameter.Eigen
