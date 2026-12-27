import BabaiDiameter.OrbitSize.Order

/-! Uniform orbit sampling and its injective encodings. -/
set_option autoImplicit false
namespace BabaiDiameter.OrbitSize
open Finset
variable {H K V A : Type*} [Group H] [Fintype H] [Field K] [AddCommGroup V] [Module K V]

theorem left (g : H) (E : H → Prop) :
    (unif H).pr (fun h => E (g*h)) = (unif H).pr E := by
  exact congrArg (fun μ : Law H => μ.pr E) (law_bijective (Equiv.mulLeft g).bijective)

theorem right (g : H) (E : H → Prop) :
    (unif H).pr (fun h => E (h*g)) = (unif H).pr E := by
  exact congrArg (fun μ : Law H => μ.pr E) (law_bijective (Equiv.mulRight g).bijective)

theorem same (ρ : H →* (V ≃ₗ[K] V)) (v : V) (g : H) :
    (unif H).pr (fun h => ρ h v = ρ g v) = (unif H).pr (fun h => ρ h v = v) := by
  rw [← left g]
  refine Law.pr_congr _ fun h => ?_
  rw [map_mul,mul_apply_eq_comp,(ρ g).injective.eq_iff]

theorem atom (ρ : H →* (V ≃ₗ[K] V)) (v w : V) :
    (unif H).pr (fun h => ρ h v = w) ≤ 1 / (orbit ρ v).card := by
  classical
  have op : 0 < ((orbit ρ v).card:ℝ) := Nat.cast_pos.mpr (positive ρ v)
  by_cases hw : w ∈ orbit ρ v
  · obtain ⟨g,_,rfl⟩ := mem_image.mp hw
    rw [same,le_div_iff₀ op,mul_comm]
    let μ := law (fun h => ρ h v)
    have eq : ∑ a ∈ orbit ρ v, μ.mass a =
        ∑ _ ∈ orbit ρ v, (unif H).pr (fun h => ρ h v = v) := by
      refine sum_congr rfl ?_
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact same ρ v x
    rw [sum_const,nsmul_eq_mul,← μ.pr_mem] at eq
    exact eq.ge.trans (μ.pr_le_one _)
  · rw [Law.pr_eq_zero _ (E:=fun h => ρ h v = w) (fun h e => hw (e ▸ mem ρ v h))]
    positivity

theorem encoded (ρ : H →* (V ≃ₗ[K] V)) (v : V) {f : V → A} (inj : Function.Injective f)
    (a : A) : (law (fun h => f (ρ h v))).mass a ≤ 1 / (orbit ρ v).card := by
  rw [Law.mass_def,pr_law]
  by_cases ha : a ∈ Set.range f
  · obtain ⟨w,rfl⟩ := ha
    simp only [inj.eq_iff]
    exact atom ρ v w
  · rw [Law.pr_eq_zero _ (fun h e => ha ⟨_,e⟩)]
    exact one_div_nonneg.mpr (Nat.cast_nonneg _)

end BabaiDiameter.OrbitSize
