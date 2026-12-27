import BabaiDiameter.Linear.Cover

/-! Independence of distinct simultaneous eigenspaces without a commutativity assumption. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

def Separates (U : I → Submodule K V) : Prop :=
  ∀ i j, i ≠ j → ∃ T : V →ₗ[K] V, (∀ k, ∀ x ∈ U k, T x ∈ U k) ∧
    (∀ x ∈ U i, T x = 0) ∧ ∀ x ∈ U j, T x = 0 → x = 0

theorem independent {U : I → Submodule K V} (sep : Separates U) (S : Finset I)
    (x : I → V) (mem : ∀ i, x i ∈ U i) (sum : ∑ i ∈ S, x i = 0) :
    ∀ i ∈ S, x i = 0 := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at sum
    have zero (j : I) (hj : j ∈ S) : x j = 0 := by
      obtain ⟨T,stable,kill,test⟩ := sep i j (fun h => hi (h ▸ hj))
      apply test _ (mem j)
      have k := congrArg T sum
      rw [map_add,kill _ (mem i),zero_add,map_sum,map_zero] at k
      exact ih (fun a => T (x a)) (fun a => stable _ _ (mem a)) k j hj
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [Finset.sum_eq_zero zero,add_zero] at sum
      exact sum
    · exact zero j h

theorem bound [Fintype I] [FiniteDimensional K V] {U : I → Submodule K V}
    (sep : Separates U) {d : ℕ} (degree : ∀ i, finrank K (U i) = d) :
    Fintype.card I * d ≤ finrank K V := by
  classical
  let f : (∀ i, U i) →ₗ[K] V :=
    { toFun := fun x => ∑ i, (x i : V)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have a := independent sep Finset.univ (fun i => (x i:V)) (fun i => (x i).property)
      (LinearMap.mem_ker.mp hx)
    exact funext fun i => Subtype.ext (a _ (Finset.mem_univ i))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi_fintype,finsum_eq_sum_of_fintype,degree,Finset.sum_const,Finset.card_univ,smul_eq_mul] using h


end BabaiDiameter.Eigen
