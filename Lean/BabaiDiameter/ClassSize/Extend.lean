import BabaiDiameter.ClassSize.Avoid

/-! Extend a list by one vector and its two translates. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B : V →ₗ[K] V)

def combination (p : K × K × K) :=
  p.1 • (LinearMap.id : V →ₗ[K] V) + p.2.1 • A + p.2.2 • B

theorem combination_apply (v : V) (a b c : K) :
    combination A B (a,b,c) v = a • v + b • A v + c • B v := rfl

theorem expand (W : Submodule K V) (v : V) :
    triple A B (W ⊔ K ∙ v) = triple A B W ⊔ K ∙ v ⊔ K ∙ A v ⊔ K ∙ B v := by
  simp only [triple,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
  ac_rfl

variable [FiniteDimensional K V]
theorem increase (U : Submodule K V) (v : V)
    (avoid : ∀ p, p ≠ 0 → combination A B p v ∉ U) :
    finrank K (U ⊔ K ∙ v ⊔ K ∙ A v ⊔ K ∙ B v : Submodule K V) = finrank K U + 3 := by
  have first : v ∉ U := by simpa [combination_apply] using avoid (1,0,0) (by simp)
  have second : A v ∉ U ⊔ K ∙ v := by
    intro mem
    obtain ⟨w,hw,_,ht,eq⟩ := mem_sup.mp mem
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
    apply avoid (-t,1,0) (by simp)
    rw [combination_apply,neg_smul,one_smul,zero_smul,add_zero,← eq,
      show -(t • v) + (w + t • v) = w by abel]
    exact hw
  have third : B v ∉ U ⊔ K ∙ v ⊔ K ∙ A v := by
    intro mem
    obtain ⟨w,hw,_,ha,eq⟩ := mem_sup.mp mem
    obtain ⟨s,rfl⟩ := mem_span_singleton.mp ha
    obtain ⟨u,hu,_,ht,rfl⟩ := mem_sup.mp hw
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
    apply avoid (-t,-s,1) (by simp)
    rw [combination_apply,neg_smul,neg_smul,one_smul,← eq,
      show -(t • v) + -(s • A v) + (u + t • v + s • A v) = u by abel]
    exact hu
  rw [finrank_sup_span_singleton third,finrank_sup_span_singleton second,
    finrank_sup_span_singleton first]

end BabaiDiameter.ClassSize
