import BabaiDiameter.Socle.Representation
import BabaiDiameter.Primitive.Records

/-! A maximal subgroup induces a faithful primitive action of the quotient by its core. -/
set_option autoImplicit false
namespace BabaiDiameter.PrimitiveAction
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}

theorem quotient (m : IsCoatom A) {p : G →* H} (sur : Function.Surjective p)
    (ker : p.ker = A.normalCore) :
    IsCoatom (A.map p) ∧ (A.map p).normalCore = ⊥ ∧ (A.map p).index = A.index := by
  have l := ker.le.trans A.normalCore_le
  have e := comap_map_eq_self l
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro eq
    rw [eq,Subgroup.comap_top] at e
    exact m.1 e.symm
  · intro D lt
    have k : A < D.comap p := by
      apply lt_of_le_not_ge (map_le_iff_le_comap.mp lt.le)
      intro h
      apply lt.not_ge
      exact (map_comap_eq_self_of_surjective sur D).ge.trans (map_mono h)
    apply comap_injective sur
    rw [m.2 _ k,Subgroup.comap_top]
  · let C := (A.map p).normalCore
    have j : C.comap p ≤ A.normalCore :=
      normal_le_normalCore.mpr ((comap_mono (A.map p).normalCore_le).trans e.le)
    change C = ⊥
    rw [← map_comap_eq_self_of_surjective sur C,Subgroup.map_eq_bot_iff]
    exact j.trans ker.ge
  · rw [index_map,sup_eq_left.mpr l,p.range_eq_top_of_surjective sur,index_top,mul_one]

theorem supplement (m : IsCoatom A) (core : A.normalCore = ⊥) [M.Normal] (z : M ≠ ⊥) :
    A ⊔ M = ⊤ := by
  apply m.2
  refine lt_of_le_not_ge le_sup_left (fun k => z (bot_unique ?_))
  exact (normal_le_normalCore.mpr (le_sup_right.trans k)).trans core.le

theorem stabilizer [M.Normal] (gen : A ⊔ M = ⊤) (core : A.normalCore = ⊥) :
    (A.subgroupOf M).normalCore = ⊥ := by
  apply bot_unique
  intro x h
  have a : x.val ∈ A := (A.subgroupOf M).normalCore_le h
  have b : x.val ∈ A.normalCore := by
    apply Primitive.tested gen a
    intro d hd
    have f : d*x.val*d⁻¹ ∈ A := h ⟨d,hd⟩
    rw [show ⁅x.val,d⁆ = x.val*(d*x.val*d⁻¹)⁻¹ by rw [commutatorElement_def]; group]
    exact A.mul_mem a (A.inv_mem f)
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (core.le b)))

end BabaiDiameter.PrimitiveAction
