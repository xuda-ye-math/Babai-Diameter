import BabaiDiameter.ClassSize.Lifts

/-! Pointwise stabilizers of a subspace and two translates. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule Restriction Real
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def triple (A B : V →ₗ[K] V) (W : Submodule K V) := W ⊔ W.map A ⊔ W.map B

theorem same_index (x g : H) : (cen (g*x*g⁻¹)).index = (cen x).index := by
  have eq : cen x = (cen (g*x*g⁻¹)).comap (MulAut.conj g).toMonoidHom := by
    ext h
    change h ∈ cen x ↔ g*h*g⁻¹ ∈ cen (g*x*g⁻¹)
    rw [mem_cen,mem_cen,Commute.conj_iff]
  rw [eq,Subgroup.index_comap_of_surjective _ (MulAut.conj g).surjective]

variable (ρ : H →* (V ≃ₗ[K] V))

theorem translate_fix {x h : H} {W : Submodule K V}
    (fix : h ∈ pointwise ρ W) (comm : h ∈ cen x) :
    h ∈ pointwise ρ (W.map (ρ x).toLinearMap) := by
  rintro _ ⟨v,hv,rfl⟩
  change ρ h (ρ x v) = ρ x v
  rw [← mul_apply_eq_comp,← map_mul,(mem_cen.mp comm).eq,map_mul,mul_apply_eq_comp,fix v hv]

theorem triple_fix (W : Submodule K V) (x y : H) :
    pointwise ρ W ⊓ (cen x ⊓ cen y) ≤
      pointwise ρ (triple (ρ x).toLinearMap (ρ y).toLinearMap W) := by
  rw [triple,pointwise_sup,pointwise_sup]
  intro h hh
  exact ⟨⟨hh.1,translate_fix ρ hh.1 hh.2.1⟩,translate_fix ρ hh.1 hh.2.2⟩

variable [Finite H]
theorem triple_volume (W : Submodule K V) (x g : H) :
    volume ρ (triple (ρ x).toLinearMap (ρ (g*x*g⁻¹)).toLinearMap W) ≤
      volume ρ W + 2*log (cen x).index := by
  have le := (index_mono (triple_fix ρ W x (g*x*g⁻¹))).trans
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul_left _ Subgroup.index_inf_le))
  rw [same_index] at le
  have lg := log_le_log (Nat.cast_pos.mpr Subgroup.index_pos) (Nat.cast_le.mpr le)
  have pos (J : Subgroup H) : 0 < (J.index:ℝ) := Nat.cast_pos.mpr Subgroup.index_pos
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (pos _).ne' (mul_pos (pos _) (pos _)).ne',
    log_mul (pos _).ne' (pos _).ne',← two_mul] at lg
  exact lg

end BabaiDiameter.ClassSize
