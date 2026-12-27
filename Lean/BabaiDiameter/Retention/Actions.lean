import BabaiDiameter.Retention.Recursion

/-! Passing from transitive actions to arbitrary permutation representations. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

universe u
variable {R : ℝ}

theorem apply_perm (h : OnSubgroups.{u} X Y R)
    {L : Type u} [Group L] [Finite L] {F : BallSystem L} {T : Finset L}
    {K : Subgroup L} [K.Normal] [Finite ι] (big : 1 ≤ X) (expensive : 6*X ≤ R)
    (g : Generating F T s X) (p : ⁅K,K⁆ = K)
    (q : L →* Equiv.Perm ι) (i : K ≤ q.ker)
    (a : (Nat.card ι:ℝ) ≤ Y) (b : (Nat.card ι:ℝ) ≤ 2*X) :
    Hold F (64*X^3*(R*s)) K q.ker := by
  let : MulAction L ι := MulAction.compHom ι q
  let D := MulAction.stabilizer L (α := ι)
  have each (j : ι) : Hold F (R*s) K (D j) := by
    apply h g p
    · intro x hx
      apply MulAction.mem_stabilizer_iff.mpr
      exact congrArg (fun f : Equiv.Perm ι => f j) (MonoidHom.mem_ker.mp (i hx))
    · have l : (D j).index ≤ Nat.card ι := by
        rw [show D j = MulAction.stabilizer L j from rfl,MulAction.index_stabilizer]
        exact Set.ncard_le_card _
      exact (Nat.cast_le.mpr l).trans a
  apply (intersection g p big b (le_mul_of_one_le_left g.pos (by linarith : 1 ≤ R))
    ((overhead_le g.pos big).trans (mul_le_mul_of_nonneg_right expensive g.pos)) D each).weaken
  intro x hx
  exact MonoidHom.mem_ker.mpr (Equiv.Perm.ext (fun j =>
    MulAction.mem_stabilizer_iff.mp (show x ∈ D j from iInf_le D j hx)))

theorem tiny_index [Finite G] (A : Subgroup G) (e : (A.index:ℝ)^2 ≤ log X) (big : 1 ≤ X) :
    (A.normalCore.index:ℝ) ≤ X := by
  have a := one_le_index A
  have ap : 0 < (A.index:ℝ) := by linarith
  have d : (A.normalCore.index:ℝ) ≤ (A.index:ℝ)^A.index := by
    exact_mod_cast A.index_normalCore_le_factorial_index.trans (Nat.factorial_le_pow _)
  apply d.trans
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ap) ap.le
  linarith only [e,l,ap]

theorem tiny (big : 1 ≤ X) (small : Y^2 ≤ log X) : OnSubgroups.{u} X Y (6*X) := by
  intro G _ _ V S s P A _ g _ l m
  have le := tiny_index A ((pow_le_pow_left₀ (by positivity) m _).trans small) big
  refine ⟨A.normalCore,inferInstance,normal_le_normalCore.mpr l,A.normalCore_le,
    (schreier _ g).mono ?_⟩
  linarith only [mul_le_mul_of_nonneg_right le g.pos,mul_nonneg (by linarith : 0 ≤ X) g.pos]

end BabaiDiameter.Retention
