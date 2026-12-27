import BabaiDiameter.Eigen.Separate

/-! Distinct scalar signatures separate subspaces by a single linear test. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable {T : Type*}

theorem values {U : I → Submodule K V} (F : T → Module.End K V)
    (χ : I → T → K) (inj : Function.Injective χ)
    (acts : ∀ i t, ∀ y ∈ U i, F t y = χ i t • y) : Separates U := by
  intro i j ne
  have diff : ∃ t, χ j t ≠ χ i t := Function.ne_iff.mp (fun h => ne (inj h.symm))
  obtain ⟨t,h⟩ := diff
  let L := F t - χ i t • LinearMap.id
  have eq (k : I) (v : V) (hv : v ∈ U k) : L v = (χ k t - χ i t) • v := by
    simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,acts k t v hv,sub_smul]
  refine ⟨L,fun k v hv => ?_,fun v hv => ?_,fun v hv zv => ?_⟩
  · rw [eq k v hv]
    exact (U k).smul_mem _ hv
  · rw [eq i v hv,sub_self,zero_smul]
  · rw [eq j v hv] at zv
    exact (smul_eq_zero.mp zv).resolve_left (sub_ne_zero.mpr h)

theorem lines [FiniteDimensional K V] [Finite I] (F : T → Module.End K V)
    (χ : I → T → K) (inj : Function.Injective χ) (v : I → V)
    (nz : ∀ i, v i ≠ 0) (acts : ∀ i t, F t (v i) = χ i t • v i) :
    Nat.card I ≤ finrank K V := by
  let : Fintype I := Fintype.ofFinite _
  let U := fun i => K ∙ v i
  have sep : Separates U := by
    apply values F χ inj
    intro i t y hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,acts,smul_comm]
  have d (i : I) : finrank K (U i) = 1 := finrank_span_singleton (nz i)
  simpa only [Nat.card_eq_fintype_card,mul_one] using bound sep d


end BabaiDiameter.Eigen
