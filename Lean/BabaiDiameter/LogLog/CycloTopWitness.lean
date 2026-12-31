import BabaiDiameter.LogLog.CycloDepth

/-! Realization of the maximum joint exponent with a prescribed scalar component. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint

variable {E G : Type*} [AddCommGroup E] [Module ℂ E]
  {W : Submodule ℂ E} {M : G → Module.End ℂ E} {h : ℕ}

theorem Depth.pow_zero (dep : Depth W M h) (g : G) (x : E) (hx : x ∈ W) :
    (M g ^ h) x = 0 := by
  have e := dep.vanish x hx (List.replicate h g) (by simp)
  rwa [List.map_replicate,List.prod_replicate] at e

theorem Depth.pow_last (dep : Depth W M h) (g t : G) (x : E) (hx : x ∈ W) :
    M t ((M g ^ (h-1)) x) = 0 := by
  have e := dep.vanish x hx (t::List.replicate (h-1) g)
    (by rw [List.length_cons,List.length_replicate]; omega)
  rwa [List.map_cons,List.map_replicate,List.prod_cons,List.prod_replicate,mul_apply_eq_comp] at e

theorem Depth.common_kernel (dep : Depth W M h) :
    ∃ y : E, y ≠ 0 ∧ ∀ t, M t y = 0 := by
  obtain ⟨x,hx,w,len,nz⟩ := dep.last
  refine ⟨(w.map M).prod x,nz,fun t => ?_⟩
  exact dep.vanish x hx (t::w) (by rw [List.length_cons,len]; omega)

variable [Group G] {S : Set G} {n : ℕ}

theorem top_witness (dep : Depth W M h) (gen : Subgroup.closure S = ⊤)
    (law : ProductLaw M) (comm : ∀ g k, Commute (M g) (M k))
    (χ : G →* ℂˣ) (pos : 1 ≤ n) (power : ∀ t, χ t ^ n = 1) (g : G) :
    ∃ u : List G, (∀ s ∈ u, s ∈ S) ∧ u.length ≤ n * (h-1) ∧ χ u.prod = 1 ∧
      ∃ x ∈ W, (M (u.prod*g)^(h-1)) x ≠ 0 := by
  obtain ⟨x,hx,w,len,nz⟩ := dep.last
  obtain ⟨B,ne⟩ := Module.Projective.exists_dual_ne_zero ℂ nz
  have ann : Vanishes M B x (h-1) := by
    intro v hv
    rw [dep.vanish x hx v (by omega),map_zero]
  obtain ⟨v,letters,size,prod⟩ := top_letters gen law pos w (len.symm ▸ ann) ne
  rw [len] at size
  have diff : difference n g v (fun t => B ((M t^(h-1)) x)) ≠ 0 := by
    rw [top_difference law comm n g v _ size.ge ann,ite_eq_left size.symm,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) prod
  obtain ⟨u,mem,short,value,nonzero⟩ := difference_word power letters diff
  rw [size] at short
  exact ⟨u,mem,short,value,x,hx,fun h => nonzero (by rw [h,map_zero])⟩

end BabaiDiameter.LogLog.Cyclo.Joint
