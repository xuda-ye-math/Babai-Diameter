import BabaiDiameter.LogLog.FrozenPoint

/-! A bad pair forces a proper suborbit. Its disjoint translate doubles
the number of points, giving a uniform decrease of logarithmic size. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen

variable {L I : Type} [Group L] {p : L →* Equiv.Perm I} {H K : Subgroup L} {i j : I}
open Real

theorem disjoint_translate (ab : IsMulCommutative H) (le : K ≤ H) {h : L}
    (hh : h ∈ H) (absent : p h j ∉ points p K j) :
    Disjoint (points p K j) (p h '' points p K j) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨v,hv,e⟩ ⟨_,⟨k,hk,rfl⟩,rfl⟩
  have eq : h*k = k*h := congrArg Subtype.val (isMulCommutative_iff.mp ab
    (⟨h,hh⟩:H) ⟨k,le hk⟩)
  apply absent
  refine ⟨k⁻¹*v,K.mul_mem (K.inv_mem hk) hv,?_⟩
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,e,Equiv.Perm.inv_eq_iff_eq,
    ← Equiv.Perm.mul_apply,← map_mul,eq,map_mul,Equiv.Perm.mul_apply]

theorem orbit_double [Finite I] (ab : IsMulCommutative H) (bad : Bad p H i j)
    (le : K ≤ H) (fix : ∀ g ∈ K, p g i = i) :
    2 * (points p K j).ncard ≤ (points p H j).ncard := by
  obtain ⟨h,hh,absent⟩ := insufficient bad le fix
  have dis := disjoint_translate ab le hh absent
  have inc : p h '' points p K j ⊆ points p H j := by
    rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨h*k,H.mul_mem hh (le hk),by rw [map_mul,Equiv.Perm.mul_apply]⟩
  have card := Set.ncard_le_ncard (Set.union_subset (points_mono le) inc)
  rwa [Set.ncard_union_eq dis,Set.ncard_image_of_injective _ (p h).injective,← two_mul] at card

theorem orbit_drop [Finite I] (ab : IsMulCommutative H) (bad : Bad p H i j)
    (le : K ≤ H) (fix : ∀ g ∈ K, p g i = i) :
    log (points p K j).ncard + 1/2 ≤ log (points p H j).ncard := by
  have pos : (0:ℝ) < (points p K j).ncard := Nat.cast_pos.mpr (points_pos _ _ _)
  have dbl : (2:ℝ) * (points p K j).ncard ≤ (points p H j).ncard := by
    exact_mod_cast orbit_double ab bad le fix
  have e := log_le_log (by positivity) dbl
  rw [log_mul (by norm_num) pos.ne'] at e
  linarith only [e,Vtlean.NonVN.half_le_log_two]

end BabaiDiameter.LogLog.Frozen
