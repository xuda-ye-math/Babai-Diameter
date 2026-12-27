import BabaiDiameter.Sharing.Product
import BabaiDiameter.Sharing.Range

/-! Counting coordinates left visible by any subgroup or by conjugation on an abelian supplement. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
variable [Finite G] [∀ i, Finite (T i)]
variable [Finite ι] [∀ i, IsSimpleGroup (T i)]
  [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem by_projection (sub : S ⊆ support δ.range)
    (vanish : ∀ x ∈ A, ∀ i ∈ S, δ x i = 1) :
    (S.ncard:ℝ) ≤ 2 * log A.index := by
  have le : A ≤ ((project T S).comp δ).ker :=
    fun x hx => MonoidHom.mem_ker.mpr (funext fun i => vanish x hx i i.2)
  have b := by_index _ (projects na sub) le
  exact (count S T).trans (mul_le_mul_of_nonneg_left (log_le_log
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr b)) (by norm_num))

theorem by_order (A : Subgroup G) : ((live δ A).ncard:ℝ) ≤ 2 * log A.index :=
  by_projection (δ:=δ) na Set.sdiff_subset (fun x hx _ m => (live_iff.mp m).2 x hx)

theorem abelian [D.Normal] (nt : A ≠ ⊤) (gen : A ⊔ D = ⊤) (ab : ⁅D,D⁆ ≤ A) :
    ((live δ A.normalCore).ncard:ℝ) ≤ 20 * log A.index^2 := by
  let B := D.map (QuotientGroup.mk' A.normalCore)
  have lo := Length.two (Primitive.two_index nt)
  have inc : log (Nat.card B) ≤ log A.index :=
    log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (Primitive.regular gen ab))
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Primitive.records gen))
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (Subgroup.index_pos.ne'))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at le
  apply (by_order (δ:=δ) na _).trans
  rw [index_eq_card A.normalCore]
  linarith only [le,Layers.automorphisms B,pow_le_pow_left₀ (Layers.card_log B) inc 2,lo,
    mul_le_mul_of_nonneg_right lo (by linarith only [lo] : 0 ≤ log A.index)]

end BabaiDiameter.Sharing
