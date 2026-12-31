import BabaiDiameter.LogLog.DepthNormalizerKernel

/-! Bisect the derived series of the transitive group. Its two
shorter actions control the common kernel at the same depth. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup

namespace Normalizer

theorem induction_bound (P : ℝ) (l : ℕ) : Statement P l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro J finite V B y trans norm fix sol done size
    by_cases lo : l ≤ 1
    · exact base lo V B y trans norm fix sol done size
    let i := l/2
    let j := l-i
    have hi : i < l := by omega
    have hj : j < l := by omega
    have eq : i+j = l := by omega
    have depth_le : depth P i ≤ depth P j := by unfold depth; omega
    have cost : depth P j + l ≤ depth P l := by unfold depth; omega
    let L := Layers.term V i
    have short : Layers.term L j = ⊥ := by
      unfold L
      rw [← Layers.add,eq,done]
    let K := Layers.term B (depth P j)
    have all_parts (z : J) : K ≤ keep (block L z) :=
      (Layers.decreasing B depth_le).trans (parts_step (ih i hi) size trans norm fix z)
    have one_part := block_step (ih j hj) size (norm_term norm i) fix short
    have endK := common_kernel trans ((Layers.le B _).trans norm) (norm_term le_normalizer i)
      all_parts one_part done
    apply bot_unique
    apply (Layers.decreasing B cost).trans
    rw [Layers.add]
    exact endK.le

end Normalizer

theorem normalizer_bound {J : Type} [Finite J]
    (V B : Subgroup (Equiv.Perm J)) (y : J)
    (trans : ∀ z : J, ∃ v ∈ V, v y = z)
    (norm : B ≤ Subgroup.normalizer (V:Set (Equiv.Perm J)))
    (fix : ∀ b ∈ B, b y = y) [Group.IsSolvable B] {l : ℕ}
    (done : Layers.term V l = ⊥) {P : ℝ} (large : 10 ≤ P) (size : (Nat.card J:ℝ) ≤ P) :
    Layers.term B (3*(l-1)+Length.total (10*(1+Real.log P)^2)) = ⊥ := by
  -- The uniform induction already applies whenever the degree is bounded by P.
  have _ := large
  exact Normalizer.induction_bound P l V B y trans norm fix inferInstance done size

end BabaiDiameter.LogLog.Depth
