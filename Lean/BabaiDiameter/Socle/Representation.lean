import BabaiDiameter.Socle.Action
import BabaiDiameter.InnerKernel.Base

/-! Every finite group acts on a semisimple product with soluble kernel and full inner image. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

open FactorAction
universe u

theorem representation (G : Type u) [Group G] [Finite G] :
    ∃ (ι : Type u) (_ : Finite ι) (T : ι → Type u) (_ : ∀ i, Group (T i))
      (_ : ∀ i, Finite (T i)) (_ : ∀ i, IsSimpleGroup (T i))
      (q : G →* MulAut (∀ i, T i)),
      (∀ i, ¬ IsMulCommutative (T i)) ∧ inn (∀ i, T i) ≤ q.range ∧
      Group.IsSolvable q.ker ∧ log (Nat.card (∀ i, T i)) ≤ log (Nat.card G) := by
  obtain ⟨N,n,b,r⟩ := radical G
  let p := QuotientGroup.mk' N
  have onto : Function.Surjective p := QuotientGroup.mk'_surjective _
  obtain ⟨I,f,T,g,t,s,na,⟨e⟩⟩ := r.split
  refine ⟨I,f,T,g,t,s,(action e).comp p,na,factor p onto _ (contains e),?_,?_⟩
  · rw [MonoidHom.ker_comp_of_injective _ _ (faithful r e),
      show p.ker = N from QuotientGroup.ker_mk' _]
    exact b
  · rw [Nat.card_congr e.toEquiv]
    exact Retention.restrict_size _ (InnerKernel.size_quotient onto le_rfl)

theorem each_size {T : ι → Type*} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
    {X : ℝ} (s : log (Nat.card (∀ i, T i)) ≤ X) (i : ι) :
    log (Nat.card (T i)) ≤ X := by
  classical
  exact InnerKernel.size_quotient (Coordinates.onto T i) s

theorem number {T : ι → Type*} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] {X : ℝ} (s : log (Nat.card (∀ i, T i)) ≤ X) :
    (Nat.card ι:ℝ) ≤ 2*X :=
  (Expenses.number T).trans (mul_le_mul_of_nonneg_left s (by norm_num))

end BabaiDiameter.Socle
