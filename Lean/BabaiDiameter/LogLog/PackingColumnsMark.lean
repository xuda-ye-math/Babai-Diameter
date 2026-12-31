import BabaiDiameter.LogLog.PackingColumnsBlocks
import BabaiDiameter.LogLog.PackingColumnsRecords

/-! Fix the marked sets and their point images. The unmarked sets are invariant. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Clusters
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {B : ℝ} {F : I → I → ℝ}

variable {G : Type}

theorem flags (T : Finset G) (ne : T.Nonempty) (v : G → Equiv.Perm I) :
    ∃ D : Finset (Finset I), ∃ U : Finset G, U ⊆ T ∧ U.Nonempty ∧
      log (T.card:ℝ) ≤ log (U.card:ℝ) + ((area (family B F)).card:ℝ) ∧
      ∀ x ∈ U, marked (family B F) (v x) = D := by
  let q (x : G) := marked (family B F) (v x)
  obtain ⟨U,ut,un,cost,fixed⟩ := fiber T ne q
  obtain ⟨x,hx⟩ := id un
  refine ⟨q x,U,ut,un,cost.trans (add_le_add le_rfl ?_),fun z hz => fixed z hz x hx⟩
  have le : T.image q ⊆ (family B F).powerset := by
    intro R hR
    obtain ⟨z,_,rfl⟩ := mem_image.mp hR
    exact mem_powerset.mpr (filter_subset _ _)
  apply (log_le_log (Nat.cast_pos.mpr (ne.image q).card_pos) (Nat.cast_le.mpr
    (card_le_card le))).trans
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [log_two_lt_d9])).trans
    (Nat.cast_le.mpr (family_card B F))

set_option maxRecDepth 4096 in
theorem marking_cost {d a : ℝ} (bp : 1000 ≤ B) (ap : 0 ≤ a) (le : d ≤ 2*a)
    {w : ℝ} (charge : w ≤ 2*B^200*(B^1000*d)) : w*B ≤ B^3000*a := by
  have b : 1 ≤ B := by linarith
  calc
    _ ≤ 2*B^200*(B^1000*(2*a))*B := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact charge.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left le (by positivity)) (by positivity))
    _ = 4*B^1201*a := by ring
    _ ≤ B^3000*a := by
      apply mul_le_mul_of_nonneg_right _ ap
      apply le_trans _ (pow_le_pow_right₀ b (by decide : 1202 ≤ 3000))
      rw [pow_succ' B 1201]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

set_option maxRecDepth 4096 in
theorem mark (bp : 1000 ≤ B) (size : log (Fintype.card I) ≤ B)
    (nn : ∀ i j, 0 ≤ F i j) (col : ∀ j, ∑ i, F i j = 1)
    (E : Finset G) (ne : E.Nonempty) (v : G → Equiv.Perm I)
    (c : G → ℝ) (cost : ∀ x, c x = ∑ i, ∑ j, (F (v x i) j - F i j)^2) :
    ∃ D : Finset (Finset I), ∃ R : Finset G, R ⊆ E ∧ R.Nonempty ∧
      log (E.card:ℝ) ≤ log (R.card:ℝ) + 1 + ((area (family B F)).card:ℝ) +
        B^3000*(unifOn E ne).ex c ∧
      (∀ x ∈ R, ∀ z ∈ R, ∀ i ∈ area D, v x i = v z i) ∧
      (∀ x ∈ R, ∀ S ∈ (family B F) \ D, ∀ i ∈ S, v x i ∈ S) := by
  have nonneg (g : G) : 0 ≤ c g := by
    rw [cost]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨T,te,tn,mean,low⟩ := half E ne c nonneg
  obtain ⟨D,U,ut,un,fixed,eq⟩ := flags (B:=B) (F:=F) T tn v
  obtain ⟨R,ru,rn,charge,stamp⟩ := points size U un v (area D)
  refine ⟨D,R,ru.trans (ut.trans te),rn,?_,stamp,?_⟩
  · obtain ⟨x,hx⟩ := un
    have price : ((area D).card:ℝ)*B ≤ B^3000*(unifOn E ne).ex c := by
      apply marking_cost bp ((unifOn E ne).ex_nonneg c nonneg) (low x (ut hx))
      rw [← eq x hx,cost]
      exact marked_area bp nn col (v x)
    linarith only [mean,fixed,charge,price]
  · intro x hx S hS
    obtain ⟨mem,good⟩ := mem_sdiff.mp hS
    rw [← eq x (ru hx)] at good
    exact not_not.mp (fun h => good (mem_filter.mpr ⟨mem,h⟩))

end Clusters
end BabaiDiameter.LogLog.Packing
