import BabaiDiameter.Passes.Residual

/-! The maximal subgroup estimate uses only a smaller permutation degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

open InnerKernel
variable {U : ℝ}

theorem maximal (big : 1 ≤ X) (hi : 2 ≤ log X) (e : 6*X ≤ R)
    (u : U ≤ 2*X) (y : Y ≤ 2*X) (sm : 20*log U^2 ≤ Y)
    (ests : Estimates.{u} X Z) (prev : OnSubgroups.{u} X Y R) :
    OnMaximal.{u} X U (bill X (fee X R Z Z)) := by
  intro L _ _ F T s K A _ g p a m low
  let f := QuotientGroup.mk' A.normalCore
  have onto : Function.Surjective f := QuotientGroup.mk'_surjective _
  have ker : f.ker = A.normalCore := QuotientGroup.ker_mk' _
  have l : K ≤ f.ker := (normal_le_normalCore.mpr a).trans ker.ge
  have sz := size_quotient onto g.size
  obtain ⟨c,w,idx⟩ := PrimitiveAction.quotient m onto ker
  obtain ⟨I,fi,H,h,d,j,q,na,inner_le,small,b,n,r⟩ :=
    PrimitiveAction.structure_of_maximal c w
  rw [idx] at small n r
  have count : (Nat.card I:ℝ) ≤ Y := by
    have t := log_le_log (Nat.cast_pos.mpr index_pos) low
    exact n.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg (one_le_index _)) t 2) (by norm_num : (0:ℝ) ≤ 20)).trans sm)
  have z : 1 ≤ Z := by linarith only [big,ests.large]
  have le := fee_ge big z e ests.large
  have each := Socle.each_size (b.trans sz)
  apply (finish (R:=fee X R Z Z) big hi (by linarith) g p l sz
    (D:=q.ker) (small.imp_right (fun v => (Nat.cast_le.mpr v).trans (low.trans u))) ?_).weaken
    (ker.le.trans A.normalCore_le)
  have sub : K ≤ (q.comp f).ker := by
    intro x hx
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (l hx),map_one]
  exact kill na prev (Socle.factor f onto q inner_le) g p sub big (count.trans y) count
    e ests.large (fun i => ests.outer _ (na i) (each i)) z
    (fun i => ests.bound _ (na i) (each i) _ (low.trans u) (r i))

end BabaiDiameter.Passes
