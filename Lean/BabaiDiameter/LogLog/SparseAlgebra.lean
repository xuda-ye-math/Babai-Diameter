import BabaiDiameter.LogLog.SparseBound

/-! Soluble radicals and normal subgroups of the small-section class.
Moving an old radical element outside the new radical doubles the reduced order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse

variable {G H : Type} [Group G] [Group H]

theorem maximal {R : Subgroup G} [R.Normal] (red : Socle.Reduced (G ⧸ R))
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] : N ≤ R := by
  let p := QuotientGroup.mk' R
  have n : (N.map p).Normal := Normal.map inferInstance p (QuotientGroup.mk'_surjective R)
  have sol : Group.IsSolvable (N.map p) :=
    Group.isSolvable_of_surjective (p.subgroupMap_surjective N)
  have h := (map_eq_bot_iff N).mp (red _ n sol)
  rwa [show p.ker = R from QuotientGroup.ker_mk' _] at h

theorem normal_image {J : Subgroup G} (R : Subgroup J) [R.Normal] :
    J ≤ Subgroup.normalizer (R.map J.subtype : Set G) := by
  apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le R)).mp
  rw [show (R.map J.subtype).subgroupOf J = R by
    apply Subgroup.map_injective J.subtype_injective
    rw [map_subgroupOf_eq_of_le (map_subtype_le R)]]
  infer_instance

theorem normal_term {R : Subgroup G} {g : G} (norm : g ∈ Subgroup.normalizer (R:Set G))
    (i : ℕ) : g ∈ Subgroup.normalizer (term R i : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at norm ⊢
  rw [Layers.map,norm]

theorem normal_commuting {x : G} (all : ∀ g : G, Commute x (g*x*g⁻¹)) :
    Group.IsSolvable (normalClosure ({x}:Set G)) := by
  let N := normalClosure ({x}:Set G)
  have sub : N ≤ centralizer (N:Set G) := by
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change x ∈ centralizer (Subgroup.closure (Group.conjugatesOfSet ({x}:Set G)) : Set G)
    rw [centralizer_closure,mem_centralizer_iff]
    intro y hy
    obtain ⟨a,ha,h⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    rw [Set.mem_singleton_iff.mp ha] at h
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    exact (all g).symm.eq
  exact Group.isSolvable_of_comm (fun a b => Subtype.ext
    (mem_centralizer_iff.mp (sub b.property) a.val a.property))

theorem doubles [Finite G] {B J : Subgroup G} (le : B ≤ J)
    {R : Subgroup B} [R.Normal] (red : Socle.Reduced (B ⧸ R))
    {N : Subgroup J} [N.Normal] [Group.IsSolvable N]
    {w : G} (old : w ∈ R.map B.subtype) (out : w ∉ N.map J.subtype) :
    2*Nat.card (B ⧸ R) ≤ Nat.card (J ⧸ N) := by
  let φ := inclusion le
  let p := (QuotientGroup.mk' N).comp φ
  have eq : p.ker = N.comap φ := by
    ext x
    change (QuotientGroup.mk' N) (φ x) = 1 ↔ φ x ∈ N
    rw [← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  have : Group.IsSolvable p.ker := by
    rw [eq]
    exact Group.isSolvable_of_isSolvable_injective
      (φ.subgroupComap_injective N (inclusion_injective le))
  have sub : p.ker ≤ R := maximal red _
  have ne : ¬ R ≤ p.ker := by
    obtain ⟨x,hx,rfl⟩ := old
    intro h
    exact out ⟨φ x,show x ∈ N.comap φ from eq.le (h hx),rfl⟩
  have two : 2 ≤ p.ker.relIndex R := by
    have h := mt relIndex_eq_one.mp ne
    have u : p.ker.relIndex R ≠ 0 := by
      intro zero
      have t := relIndex_mul_index sub
      rw [zero,zero_mul,index_ker] at t
      exact Nat.card_pos.ne t
    omega
  rw [← index_eq_card]
  apply (Nat.mul_le_mul_right _ two).trans
  rw [relIndex_mul_index sub,index_ker]
  exact p.range.card_le_card_group

/-- In the small-section class the largest normal subgroup contains
every small normal subgroup, by extension closure. -/
theorem largest_small [Finite G] (b : ℝ) :
    ∃ D : Subgroup G, Small b D ∧
      ∀ N : Subgroup G, N.Normal → Small b N → N ≤ D := by
  let U := {K : Subgroup G | K.Normal ∧ Small b K}
  have init : (⊥ : Subgroup G) ∈ U := ⟨inferInstance,small_solvable b _⟩
  obtain ⟨D,⟨n,h⟩,maxi⟩ := (Set.toFinite U).exists_maximal ⟨_,init⟩
  refine ⟨D,h,?_⟩
  intro N normal sm
  have s : Small b (N ⊔ D) := by
    apply small_extension (QuotientGroup.mk' D)
    · rw [Subgroup.map_sup, (map_eq_bot_iff D).mpr (QuotientGroup.ker_mk' D).ge, sup_bot_eq]
      exact sm.map _
    rw [QuotientGroup.ker_mk']
    exact h.subgroup inf_le_right
  exact le_sup_left.trans (maxi ⟨inferInstance,s⟩ le_sup_right)

end Sparse
end BabaiDiameter.LogLog
