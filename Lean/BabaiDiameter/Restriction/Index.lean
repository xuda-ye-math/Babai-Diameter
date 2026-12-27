import BabaiDiameter.Restriction.Pointwise

/-! Submodularity of logarithmic orbit size. -/
set_option autoImplicit false
namespace BabaiDiameter.Restriction
open Module Submodule OrbitSize Real
variable {H K V : Type*} [Group H] [Finite H] [Field K] [AddCommGroup V] [Module K V]

theorem index_mono {A B : Subgroup H} (h : A ≤ B) : B.index ≤ A.index :=
  Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le h)

theorem index_product {A B C : Subgroup H} (h : A ≤ C) (k : B ≤ C) :
    (A ⊓ B).index * C.index ≤ A.index * B.index := by
  have rel : A.relIndex B ≤ A.relIndex C :=
    Subgroup.relIndex_le_of_le_right k (show (A.subgroupOf C).index ≠ 0 from Subgroup.index_pos.ne')
  rw [Subgroup.index_inf,mul_right_comm,← Subgroup.relIndex_mul_index h]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rel)

noncomputable def volume (ρ : H →* (V ≃ₗ[K] V)) (U : Submodule K V) :=
  log (pointwise ρ U).index

variable (ρ : H →* (V ≃ₗ[K] V))

omit [Finite H] in
theorem volume_map (U : Submodule K V) (g : H) :
    volume ρ (U.map (ρ g).toLinearMap) = volume ρ U := by
  unfold volume
  rw [translated ρ U g,Subgroup.index_comap_of_surjective _ (MulAut.conj g).surjective]

theorem volume_submodular (U W : Submodule K V) :
    volume ρ (U ⊔ W) + volume ρ (U ⊓ W) ≤ volume ρ U + volume ρ W := by
  have pos (P : Subgroup H) : 0 < (P.index:ℝ) := Nat.cast_pos.mpr Subgroup.index_pos
  unfold volume
  rw [← log_mul (pos _).ne' (pos _).ne',← log_mul (pos _).ne' (pos _).ne',
    pointwise_sup]
  apply log_le_log (mul_pos (pos _) (pos _))
  exact_mod_cast index_product (anti ρ (inf_le_left (a:=U) (b:=W))) (anti ρ inf_le_right)

end BabaiDiameter.Restriction
