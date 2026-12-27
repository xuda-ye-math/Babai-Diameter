import BabaiDiameter.Restriction.Lower

/-! Bound subgroup indices by recording images of test vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.Restriction
open Module Submodule OrbitSize Real
variable {H K V A : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  (ρ : H →* (V ≃ₗ[K] V))

theorem records [Finite A] {J : Subgroup H} (f : H → A)
    (detect : ∀ a b, f a = f b → a⁻¹*b ∈ J) :
    J.index ≤ Nat.card A := by
  rw [Subgroup.index_eq_card]
  apply Nat.card_le_card_of_injective (fun x : H ⧸ J => f x.out)
  intro x y h
  have eq := QuotientGroup.eq.mpr (detect _ _ h)
  rwa [QuotientGroup.out_eq',QuotientGroup.out_eq'] at eq

theorem image_equal {a b : H} {v : V} (eq : ρ a v = ρ b v) : ρ (a⁻¹*b) v = v := by
  rw [map_mul,mul_apply_eq_comp,← eq,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,
    map_one,one_apply_eq_self]

theorem fix_span (W : Set V) (a : H) (h : ∀ v ∈ W, ρ a v = v) :
    a ∈ pointwise ρ (span K W) := by
  intro v hv
  induction hv using span_induction with
  | mem v hv => exact h v hv
  | zero => exact map_zero _
  | add x y _ _ p q => rw [map_add,p,q]
  | smul c x _ p => rw [map_smul,p]

variable [Fintype K] [FiniteDimensional K V]

theorem count_vectors {m : ℕ} (v : Fin m → V) :
    (pointwise ρ (span K (Set.range v))).index ≤
      (Fintype.card K ^ finrank K V)^m := by
  classical
  let : Fintype V := @Fintype.ofFinite _ (finiteSpace K V)
  have le := records (J:=pointwise ρ (span K (Set.range v)))
    (fun g i => ρ g (v i)) (by
      intro a b h
      apply fix_span
      rintro _ ⟨i,rfl⟩
      exact image_equal ρ (congrFun h i))
  rwa [Nat.card_eq_fintype_card,Fintype.card_fun,Module.card_fintype (finBasis K V),
    Fintype.card_fin,Fintype.card_fin] at le

theorem span_volume [Finite H] {m : ℕ} (v : Fin m → V) :
    volume ρ (span K (Set.range v)) ≤ m*(finrank K V*log (Fintype.card K)) := by
  unfold volume
  have le := log_le_log (Nat.cast_pos.mpr Subgroup.index_pos)
    (Nat.cast_le.mpr (count_vectors ρ v))
  rwa [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at le

end BabaiDiameter.Restriction
