import BabaiDiameter.Sharing.Transitive
import BabaiDiameter.Detection.Visible

/-! Every coordinate moving a point is visible on its orbit. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}

open Detection
variable [Finite ι] [∀ i, IsSimpleGroup (T i)] {m : ℕ} {L : Subgroup H}
  {p : L →* (∀ i, T i)} (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem survives (onto : Function.Surjective p) (endAt : Layers.term p.ker m = ⊥)
    {u : L} (a : Active p m i u) {K : Subgroup L} [K.Normal] (move : u ∉ K) :
    i ∈ live p K := by
  have pn : p.range.Normal := by rw [p.range_eq_top_of_surjective onto]; infer_instance
  have kn := normal_image (δ:=p) na K
  refine ⟨?_,fun m => move (absorb endAt ?_ a.1)⟩
  · classical
    obtain ⟨x,nx⟩ := exists_ne (1:T i)
    exact ⟨Pi.mulSingle i x,onto _,by rwa [Pi.mulSingle_eq_same]⟩
  rw [Subgroup.map_comap_eq]
  apply inf_le_right.trans
  rw [map_eq na K]
  exact Sections.mono (Set.singleton_subset_iff.mpr m)

open MulAction
theorem point [Finite L] [∀ i, Finite (T i)] (onto : Function.Surjective p)
    (endAt : Layers.term p.ker m = ⊥) {J : Type*} [Finite J] [MulAction L J]
    (j : J) {u : ι → L} (a : ∀ i, Active p m i (u i)) :
    (({i | u i • j ≠ j} : Set ι).ncard:ℝ) ≤ 20 * log (Nat.card J)^2 := by
  have pn : p.range.Normal := by rw [p.range_eq_top_of_surjective onto]; infer_instance
  let A := stabilizer L j
  have sub : {i | u i • j ≠ j} ⊆ live p A.normalCore :=
    fun i h => survives na onto endAt (a i) (fun e => h (mem_stabilizer_iff.mp (A.normalCore_le e)))
  have le : A.index ≤ Nat.card J := by
    rw [show A = stabilizer L j from rfl,index_stabilizer]
    exact Set.ncard_le_card _
  apply (Nat.cast_le.mpr (Set.ncard_le_ncard sub)).trans
  exact (transitive na endAt A le_rfl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (log_nonneg (by exact_mod_cast (Subgroup.index_pos (H:=A))))
    (log_le_log (Nat.cast_pos.mpr Subgroup.index_pos) (Nat.cast_le.mpr le)) _) (by norm_num))

end BabaiDiameter.Sharing
