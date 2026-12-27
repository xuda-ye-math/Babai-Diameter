import BabaiDiameter.Sharing.Core
import BabaiDiameter.Sharing.Primitive

/-! The number of quotient coordinates visible on a transitive action is logarithmic squared. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
variable [Finite ι] [∀ i, IsSimpleGroup (T i)]
  [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem split_live {m : ℕ} (endAt : Layers.term δ.ker m = ⊥)
    (A D : Subgroup G) [D.Normal] :
    (live δ A.normalCore).ncard ≤ (live δ D).ncard +
      (live (δ.comp D.subtype) (A.subgroupOf D).normalCore).ncard := by
  have t := core_image na endAt A D _ (A.subgroupOf D).normalCore_le
  apply le_trans _ (Set.ncard_union_le _ _)
  refine Set.ncard_le_ncard ?_
  intro i hi
  by_cases h : i ∈ support (D.map δ)
  · right
    refine ⟨by rw [live_id]; exact h,?_⟩
    rintro ⟨x,hx,n⟩
    exact hi.2 ⟨x,t hx,n⟩
  exact .inl ⟨hi.1,h⟩

omit [δ.range.Normal] na [Finite ι] [∀ i, IsSimpleGroup (T i)] in
theorem index_budget [Finite G] (lt : A < D) :
    20 * log D.index^2 + 20 * log (A.subgroupOf D.normalCore).index^2 ≤ 20 * log A.index^2 := by
  have p : 0 < (A.subgroupOf D).index := Subgroup.index_pos
  have q : 0 < D.index := Subgroup.index_pos
  have s : 0 < (A.subgroupOf D.normalCore).index := Subgroup.index_pos
  have f := relIndex_mul_index lt.le
  change (A.subgroupOf D).index * D.index = A.index at f
  rw [← f,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr p.ne') (Nat.cast_ne_zero.mpr q.ne')]
  have le : (A.subgroupOf D.normalCore).index ≤ (A.subgroupOf D).index :=
    Subgroup.relIndex_le_of_le_right D.normalCore_le p.ne'
  have b := log_le_log (Nat.cast_pos.mpr s) (Nat.cast_le.mpr le)
  have u := log_nonneg (show 1 ≤ ((A.subgroupOf D.normalCore).index:ℝ) by exact_mod_cast s)
  have v := log_nonneg (show 1 ≤ (D.index:ℝ) by exact_mod_cast q)
  nlinarith only [pow_le_pow_left₀ u b 2,mul_nonneg (u.trans b) v]

end BabaiDiameter.Sharing
