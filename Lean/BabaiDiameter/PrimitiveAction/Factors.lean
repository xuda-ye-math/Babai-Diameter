import BabaiDiameter.PrimitiveAction.Abelian
import BabaiDiameter.Sharing.Transitive
import BabaiDiameter.Sections.Permutation

/-! Counting factors and bounding their representation degrees in a faithful coset action. -/
set_option autoImplicit false
namespace BabaiDiameter.PrimitiveAction
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
  [∀ i, IsSimpleGroup (T i)] [Finite G]

omit [Finite G] in
theorem faithful (core : A.normalCore = ⊥) : FaithfulSMul G (G ⧸ A) := by
  have e : Function.Injective (MulAction.toPermHom G (G ⧸ A)) := by
    apply (MulAction.toPermHom G (G ⧸ A)).ker_eq_bot_iff.mp
    rw [← normalCore_eq_ker,core]
  exact ⟨fun h => e (Equiv.Perm.ext h)⟩

theorem transitive_factors (na : ∀ i, ¬ IsMulCommutative (T i)) (e : (∀ i, T i) ≃* G)
    (core : A.normalCore = ⊥) : (Nat.card ι:ℝ) ≤ 20*log A.index^2 ∧
    ∀ i, Sections.Degree (T i) A.index := by
  classical
  let p := e.symm.toMonoidHom
  have sur : Function.Surjective p := e.symm.surjective
  have n : p.range.Normal := by rw [p.range_eq_top_of_surjective sur]; infer_instance
  have k : term p.ker 0 = ⊥ := p.ker_eq_bot_iff.mpr e.symm.injective
  have l : Sharing.live p A.normalCore = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    rw [Sharing.live_iff,core]
    obtain ⟨x,hx⟩ := exists_ne (1:T i)
    obtain ⟨y,hy⟩ := sur (Pi.mulSingle i x)
    refine ⟨⟨y,?_⟩,fun z hz => ?_⟩
    · rw [hy,Pi.mulSingle_eq_same]
      exact hx
    · rw [Subgroup.mem_bot.mp hz,map_one]; rfl
  have a := Sharing.transitive na k A le_rfl
  rw [l,Set.ncard_univ] at a
  refine ⟨a,fun i => ?_⟩
  have := faithful core
  rw [index_eq_card]
  exact Sections.of_permutation (G ⧸ A) ((Pi.evalMonoidHom T i).comp p)
    ((Coordinates.onto T i).comp sur)

theorem factors [M.Normal] (na : ∀ i, ¬ IsMulCommutative (T i)) (e : (∀ i, T i) ≃* M)
    (gen : A ⊔ M = ⊤) (core : A.normalCore = ⊥) :
    (Nat.card ι:ℝ) ≤ 20*log A.index^2 ∧ ∀ i, Sections.Degree (T i) A.index := by
  have h : (A.subgroupOf M).index ≤ A.index := by
    have b : A.relIndex ⊤ = A.index := relIndex_top_right _
    exact (relIndex_le_of_le_right (le_top : M ≤ ⊤) (by rw [b]; exact index_pos.ne')).trans b.le
  obtain ⟨z,d⟩ := transitive_factors na e (stabilizer gen core)
  have l := log_le_log (Nat.cast_pos.mpr index_pos) (Nat.cast_le.mpr h)
  exact ⟨z.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_nonneg (one_le_index _)) l _) (by norm_num)),fun i => (d i).mono h⟩

end BabaiDiameter.PrimitiveAction
