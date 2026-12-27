import BabaiDiameter.Retention.Budget
import BabaiDiameter.Retention.Core

/-! Refining one maximal block using a single recursion in the block stabilizer. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

variable [Finite G] {R : ℝ}

theorem two_index (e : D ≠ ⊤) : 2 ≤ D.index := by
  have f : D.index ≠ 1 := mt index_eq_one.mp e
  have a := index_pos (H := D)
  omega

theorem refine_block [P.Normal] [Fintype D] (big : 1 ≤ X) (large : 1 ≤ R)
    (g : Generating V S s X) (p : ⁅P,P⁆ = P) (l : A ≤ D) (e : D ≠ ⊤)
    (m : Hold V (R*s) P D)
    (h : Hold (V.restrict D)
      (cost X R (A.subgroupOf D).index (3*(D.index*s))) (P.subgroupOf D) (A.subgroupOf D)) :
    Hold V (cost X R A.index s) P A := by
  obtain ⟨B,n,pB,i,c⟩ := m
  have sn := g.pos
  have b : (2:ℝ) ≤ D.index := by exact_mod_cast two_index e
  have a := one_le_index (A.subgroupOf D)
  have hn : 0 ≤ cost X R (A.subgroupOf D).index (3*(D.index*s)) :=
    le_trans (by positivity) (cost_ge big large a (by positivity))
  obtain ⟨N,k,u,j,sub,v⟩ := meet_normal g p pB i c (by positivity)
    (schreier D g) (by positivity) h hn
  obtain ⟨r,l',w,y,z⟩ := budget big large a b sn
  have t := descend g p u j i k (v.mono y) c (by positivity) l' w
  have total : ((A.subgroupOf D).index:ℝ)*D.index = A.index := by
    exact_mod_cast relIndex_mul_index l
  rw [total] at z
  exact (t.mono z).weaken (N.normalCore_le.trans sub)

theorem strict_drop (l : A ≤ D) (e : D ≠ ⊤) : (A.subgroupOf D).index < A.index := by
  have f : (A.subgroupOf D).index * D.index = A.index := relIndex_mul_index l
  have u : 0 < (A.subgroupOf D).index := index_pos
  have k := Nat.mul_lt_mul_of_pos_left (show 1 < D.index from two_index e) u
  simpa only [mul_one,f] using k

end BabaiDiameter.Retention
