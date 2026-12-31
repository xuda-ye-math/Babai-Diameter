import BabaiDiameter.Sharing.Transitive

/-! The cost of a set of simple factors is the logarithm of the order of their product.
If a subgroup vanishes on every one of these coordinates, its index pays this cost. -/
set_option autoImplicit false

noncomputable section
namespace BabaiDiameter.LogLog
open Real Sharing Sections Subgroup
open scoped Classical
variable {ι : Type} [Finite ι]

def weightSum (T : ι → Type) (S : Set ι) : ℝ :=
  ∑ i ∈ (Set.toFinite S).toFinset, log (Nat.card (T i) : ℝ)

variable {S U V : Set ι} (T : ι → Type)

theorem weightSum_empty : weightSum T ∅ = 0 := by
  rw [weightSum,Set.Finite.toFinset_empty,Finset.sum_empty]

theorem weightSum_singleton (i : ι) :
    weightSum T {i} = log (Nat.card (T i)) := by
  rw [weightSum,Set.Finite.toFinset_singleton,Finset.sum_singleton]

variable [∀ i, Group (T i)] [∀ i, Finite (T i)]

theorem weightSum_mono (sub : S ⊆ U) :
    weightSum T S ≤ weightSum T U :=
  Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_mono sub)
    fun i _ _ => Layers.card_log (T i)

theorem weightSum_union_le (sub : S ⊆ U ∪ V) :
    weightSum T S ≤ weightSum T U + weightSum T V := by
  apply (weightSum_mono T sub).trans
  unfold weightSum
  rw [Set.Finite.toFinset_union (Set.toFinite U) (Set.toFinite V),← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Layers.card_log (T i))

theorem weightSum_product (S : Set ι) :
    weightSum T S = log (Nat.card (∀ i : S, T i)) := by
  let : Fintype S := Fintype.ofFinite _
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact Finset.sum_subtype (p:=fun i => i ∈ S) _ (fun _ => (Set.toFinite S).mem_toFinset) _

namespace Weighted
variable {T} {G : Type} [Group G] [Finite G] {δ : G →* (∀ i, T i)} {A : Subgroup G}
  [∀ i, IsSimpleGroup (T i)] [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem projection (sub : S ⊆ support δ.range) (vanish : ∀ x ∈ A, ∀ i ∈ S, δ x i = 1) :
    weightSum T S ≤ log A.index := by
  have le : A ≤ ((project T S).comp δ).ker :=
    fun x hx => MonoidHom.mem_ker.mpr (funext fun i => vanish x hx i i.2)
  rw [weightSum_product]
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (by_index _ (projects na sub) le))

theorem order (A : Subgroup G) : weightSum T (live δ A) ≤ log A.index :=
  projection (δ:=δ) na Set.sdiff_subset (fun x hx _ m => (live_iff.mp m).2 x hx)

end Weighted
end BabaiDiameter.LogLog
