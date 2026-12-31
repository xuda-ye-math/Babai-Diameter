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

end BabaiDiameter.Sharing
