import BabaiDiameter.LogLog.DepthFinish
import BabaiDiameter.LogLog.World
import BabaiDiameter.LogLog.RecordsCosets

/-! Restrict a table to a single fiber of a reduced quotient of its difference group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup
open scoped Classical

namespace PackingReduction
variable {G Y : Type}

theorem largest [Finite Y] (T : Finset G) (ne : T.Nonempty) (q : G → Y) :
    ∃ B : Finset G, B ⊆ T ∧ B.Nonempty ∧
      log (T.card:ℝ) ≤ log (B.card:ℝ) + log (Nat.card Y) ∧
      ∀ u ∈ B, ∀ v ∈ B, q u = q v := by
  let : Fintype Y := Fintype.ofFinite Y
  have : Nonempty Y := ne.to_subtype.map (fun x => q x.val)
  let C (y : Y) := T.filter (fun x => q x = y)
  obtain ⟨a,_,best⟩ := Finset.exists_max_image Finset.univ (fun y => (C y).card)
    Finset.univ_nonempty
  have hit : Set.MapsTo q (T:Set G) (↑(Finset.univ : Finset Y) : Set Y) := fun _ _ => Finset.mem_univ _
  have num : T.card ≤ Nat.card Y * (C a).card := by
    rw [Finset.card_eq_sum_card_fiberwise hit,Nat.card_eq_fintype_card,← Finset.card_univ,
      ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ best
  have tp := Finset.card_pos.mpr ne
  have cp : 0 < (C a).card := Nat.pos_of_ne_zero fun z => by
    rw [z,mul_zero] at num
    exact tp.not_ge num
  refine ⟨C a,Finset.filter_subset _ _,Finset.card_pos.mp cp,?_,?_⟩
  · have le := log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr num)
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr cp).ne',
      add_comm] at le
    exact le
  · intro u hu v hv
    exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm

variable [Group G] [Finite G]

theorem soluble {T : Finset G} (ne : T.Nonempty) {J : Subgroup G}
    (eq : J = closure (Depth.diff T : Set G))
    (R : Subgroup J) [R.Normal] [Group.IsSolvable R] :
    ∃ B : Finset G, B ⊆ T ∧ B.Nonempty ∧
      log (T.card:ℝ) ≤ log (B.card:ℝ) + log (Nat.card (J ⧸ R)) ∧
      Group.IsSolvable (closure (Depth.diff B : Set G)) := by
  obtain ⟨q,S,s,sol⟩ := Records.fibers eq R
  obtain ⟨x,hx⟩ := ne
  obtain ⟨B,bt,bn,num,same⟩ := largest T ⟨x,hx⟩ (fun z => q (x⁻¹*z))
  refine ⟨B,bt,bn,num,?_⟩
  have inc : (Depth.diff B:Set G) ⊆ (S:Set G) := by
    rw [s]
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Depth.mem_diff.mp hz
    exact ⟨x⁻¹*u,Depth.mem_diff.mpr ⟨x,hx,u,bt hu,rfl⟩,
      x⁻¹*v,Depth.mem_diff.mpr ⟨x,hx,v,bt hv,rfl⟩,same u hu v hv,by group⟩
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective (closure_mono inc))

end PackingReduction
end BabaiDiameter.LogLog
