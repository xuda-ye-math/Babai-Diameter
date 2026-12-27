import BabaiDiameter.Sharing.Amount

/-! The first product consumes at most logarithmic squared multiplicity per matrix coordinate. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
open Detection
variable [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]
  {m : ℕ} {L : Subgroup H} {p : L →* (∀ i, T i)} {b : ℝ}
  {I J : Type*} [Fintype I] {e : I → J}

theorem permutations [Fintype J] [Nonempty I] (na : ∀ i, ¬ IsMulCommutative (T i))
    (onto : Function.Surjective e) {A : Subgroup (Equiv.Perm J)}
    (v : Visible T A m (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j))) :
    (Nat.card ι:ℝ)*b ≤ 160 * Fintype.card I * log (2*Fintype.card I)^2 := by
  obtain ⟨p,h,l,t⟩ := v.data
  choose u a k using t
  have low (i) : b ≤ 8 * Blocks.weight e (fun j => (u i).val j ≠ j) :=
    k i (fun w => (a i).2 (Subtype.ext w))
  have high (j) : (({i | (u i).val j ≠ j} : Set ι).ncard:ℝ) ≤ 20 * log (2*Fintype.card I)^2 := by
    have : Nonempty J := Nonempty.map e ‹Nonempty I›
    have le : (Nat.card J:ℝ) ≤ 2*Fintype.card I := by
      rw [Nat.card_eq_fintype_card]
      linarith only [show (Fintype.card J:ℝ) ≤ Fintype.card I from
        Nat.cast_le.mpr (Fintype.card_le_of_surjective _ onto),Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
    apply (point na h l j a).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (log_nonneg (by exact_mod_cast (Nat.card_pos (α:=J))))
      (log_le_log (Nat.cast_pos.mpr Nat.card_pos) le) _) (by norm_num)
  exact (add_weight (R:=fun i j => (u i).val j ≠ j) low high).trans_eq (by ring)

end BabaiDiameter.Sharing
