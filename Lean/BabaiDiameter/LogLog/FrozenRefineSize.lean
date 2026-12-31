import BabaiDiameter.LogLog.FrozenRefineAction

/-! Cardinality estimates for the image, the block permutations, and the records. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}
open Real

theorem slow_power (lo : 100 ≤ R) (slow : R^4000 ≤ Z) {m k : ℕ} (h : m ≤ R)
    (le : k ≤ 4000) : m^k ≤ Z :=
  (Nat.pow_le_pow_left h k).trans ((pow_le_pow_right₀ (show 1 ≤ R by omega) le).trans slow)

theorem log_le {D E : Type} [Nonempty D] [Finite D] (le : Nat.card D ≤ Nat.card E) :
    log (Nat.card D) ≤ log (Nat.card E) :=
  log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)

theorem additive_size [Finite G] (B : Subgroup G) (size : log (Nat.card G) ≤ (Z:ℝ)) :
    log (Nat.card (Additive B)) ≤ (Z:ℝ) := by
  apply le_trans _ size
  apply log_le
  exact Nat.card_le_card_of_injective (fun x : Additive B => x.toMul.val)
    (Subtype.val_injective.comp Additive.toMul.injective)

variable [Fintype J] [Nonempty J]

theorem log_perm (lo : 100 ≤ R) (slow : R^4000 ≤ Z) (dim : Fintype.card J ≤ R) :
    log (Nat.card (Equiv.Perm J)) ≤ (Z:ℝ) := by
  let m := Fintype.card J
  have pos : 0 < (m:ℝ) := by exact_mod_cast Fintype.card_pos (α:=J)
  rw [Nat.card_perm,Nat.card_eq_fintype_card]
  apply (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.factorial_le_pow m))).trans
  rw [Nat.cast_pow,Real.log_pow]
  apply (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos pos).trans (sub_le_self _ zero_le_one))
    pos.le).trans
  rw [← sq]
  exact_mod_cast slow_power lo slow dim (by decide : 2 ≤ 4000)

theorem paired_size [Finite G] (norm : H ≤ Subgroup.normalizer (B : Set G))
    (lo : 100 ≤ R) (slow : R^4000 ≤ Z) (dim : Fintype.card J ≤ R)
    (size : log (Nat.card G) ≤ (Z:ℝ)) :
    log (Nat.card ((conjugation norm).range × Equiv.Perm J)) ≤ 2*(Z:ℝ) := by
  have card := Nat.card_le_card_of_surjective _ (conjugation norm).rangeRestrict_surjective
  have bound := log_le (card.trans (Nat.card_le_card_of_injective H.subtype H.subtype_injective))
  rw [Nat.card_prod,Nat.cast_mul,log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Nat.cast_pos.mpr Nat.card_pos).ne',two_mul]
  exact add_le_add (bound.trans size) (log_perm lo slow dim)

theorem record_size (dim : Fintype.card J ≤ R) (P : Finset J)
    (points : (P.card:ℝ) ≤ 64*log (Fintype.card J)) :
    log (Fintype.card (↥P → J)) ≤ 64*(log R)^2 := by
  have h : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α:=J)
  have le := log_le_log (zero_lt_one.trans_le h) (Nat.cast_le.mpr dim)
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,Real.log_pow,sq,← mul_assoc]
  exact mul_le_mul (points.trans (mul_le_mul_of_nonneg_left le (by norm_num))) le
    (log_nonneg h) ((Nat.cast_nonneg _).trans
      (points.trans (mul_le_mul_of_nonneg_left le (by norm_num))))

end BabaiDiameter.LogLog.Frozen
