import BabaiDiameter.LogLog.WeightedTransitive
import BabaiDiameter.Sharing.Movement

/-! Sum the logarithmic orders of all factors moving a given point, then exchange
the point and factor sums. Each original matrix coordinate contributes once. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Sharing Detection Subgroup
open scoped Classical
variable {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
  {m : ℕ} {b C : ℝ} {I J : Type} [Fintype I] {e : I → J}

namespace Weighted
open Finset MulAction

theorem add_weight {R : ι → J → Prop} {c a : ℝ} (an : 0 ≤ a)
    (low : ∀ i, b ≤ a * Blocks.weight e (R i))
    (high : ∀ j, weightSum T {i | R i j} ≤ c) :
    weightSum T Set.univ * b ≤ a * (Fintype.card I * c) := by
  let : Fintype ι := Fintype.ofFinite _
  rw [weightSum,Set.Finite.toFinset_univ,sum_mul]
  have h (i : ι) (_ : i ∈ univ) : log (Nat.card (T i)) * b ≤
      a * (log (Nat.card (T i)) * Blocks.weight e (R i)) :=
    (mul_le_mul_of_nonneg_left (low i) (Layers.card_log (T i))).trans_eq (mul_left_comm _ _ _)
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ an
  unfold Blocks.weight
  simp_rw [mul_sum]
  rw [sum_comm]
  have k (x : I) (_ : x ∈ univ) :
      ∑ i, log (Nat.card (T i)) * (if R i (e x) then 1 else 0) ≤ c := by
    have q := high (e x)
    rw [weightSum,Set.Finite.toFinset_ofPred,Finset.sum_filter] at q
    simpa only [mul_ite,mul_one,mul_zero] using q
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) k

theorem point [∀ i, IsSimpleGroup (T i)]
    (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (reduced : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    {H : Type} [Group H] {L : Subgroup H} [Finite L] {p : L →* (∀ i, T i)}
    (onto : Function.Surjective p) (endAt : Layers.term p.ker m = ⊥)
    [Finite J] [MulAction L J] (j : J) {u : ι → L} (a : ∀ i, Active p m i (u i)) :
    weightSum T {i | u i • j ≠ j} ≤ 100*C*log (Nat.card J)^2 := by
  have pn : p.range.Normal := by rw [p.range_eq_top_of_surjective onto]; infer_instance
  let A := stabilizer L j
  have sub : {i | u i • j ≠ j} ⊆ live p A.normalCore :=
    fun i h => survives na onto endAt (a i) (fun t => h (mem_stabilizer_iff.mp (A.normalCore_le t)))
  have le : A.index ≤ Nat.card J := by
    rw [show A = stabilizer L j from rfl,index_stabilizer]
    exact Set.ncard_le_card _
  apply (weightSum_mono T sub).trans
  apply (weighted_transitive degree ch na reduced endAt A).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (log_nonneg (by exact_mod_cast (Subgroup.index_pos (H:=A))))
    (log_le_log (Nat.cast_pos.mpr Subgroup.index_pos) (Nat.cast_le.mpr le)) _) (by positivity)

end Weighted

theorem weighted_permutations [∀ i, IsSimpleGroup (T i)] [Fintype J] [Nonempty I]
    (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (reduced : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    (onto : Function.Surjective e) {A : Subgroup (Equiv.Perm J)}
    (v : Visible T A m (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j))) :
    weightSum T Set.univ * b ≤ 800*C*Fintype.card I*log (2*Fintype.card I)^2 := by
  obtain ⟨p,h,l,t⟩ := v.data
  choose u a k using t
  have low (i) : b ≤ 8 * Blocks.weight e (fun j => (u i).val j ≠ j) :=
    k i (fun w => (a i).2 (Subtype.ext w))
  have high (j) :
      weightSum T {i | (u i).val j ≠ j} ≤ 100*C*log (2*Fintype.card I)^2 := by
    have : Nonempty J := Nonempty.map e ‹Nonempty I›
    have le : (Nat.card J:ℝ) ≤ 2*Fintype.card I := by
      rw [Nat.card_eq_fintype_card]
      exact (Nat.cast_le.mpr (Fintype.card_le_of_surjective _ onto)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
    apply (Weighted.point degree ch na reduced h l j a).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (log_nonneg (by exact_mod_cast (Nat.card_pos (α:=J))))
      (log_le_log (Nat.cast_pos.mpr Nat.card_pos) le) _) (by positivity)
  exact (Weighted.add_weight (R:=fun i j => (u i).val j ≠ j) (by norm_num)
    low high).trans_eq (by ring)

end BabaiDiameter.LogLog
