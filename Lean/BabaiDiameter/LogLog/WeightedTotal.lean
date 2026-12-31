import BabaiDiameter.LogLog.Weighted

/-! Summing over components without a uniform movement hypothesis. Each factor
contributes to at least one component, with repetitions allowed on the right. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Sharing Detection Subgroup
open scoped Classical
variable {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
  {m : ℕ} {I J : Type}

namespace Weighted
open Finset MulAction

theorem cover [Fintype J] (T : ι → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (S : J → Set ι) (hits : ∀ i, ∃ j, i ∈ S j) :
    weightSum T Set.univ ≤ ∑ j, weightSum T (S j) := by
  let : Fintype ι := Fintype.ofFinite _
  rw [weightSum,Set.Finite.toFinset_univ]
  calc
    _ ≤ ∑ i, ∑ j, if i ∈ S j then log (Nat.card (T i)) else 0 := by
      apply sum_le_sum
      intro i _
      obtain ⟨j,hj⟩ := hits i
      refine le_trans ?_ (single_le_sum (fun k _ => ?_) (mem_univ j))
      · rw [ite_eq_left hj]
      · split
        · exact Layers.card_log _
        · exact le_rfl
    _ = ∑ j, weightSum T (S j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter,weightSum]
      congr 1
      ext
      simp

theorem log_square {x : ℝ} (lo : 1 ≤ x) : log x ^ 2 ≤ x :=
  (pow_le_pow_left₀ (log_nonneg lo) (log_le_sqrt (zero_le_one.trans lo)) 2).trans_eq
    (sq_sqrt (zero_le_one.trans lo))

theorem orbits [∀ i, IsSimpleGroup (T i)] {C : ℝ}
    (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (reduced : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    {H : Type} [Group H] {L : Subgroup H} [Finite L] {p : L →* (∀ i, T i)}
    (onto : Function.Surjective p) (endAt : Layers.term p.ker m = ⊥)
    {u : ι → L} (a : ∀ i, Active p m i (u i))
    (J : Type) [Finite J] [MulAction L J] [FaithfulSMul L J] :
    weightSum T Set.univ ≤ 100*C*Nat.card J := by
  let Q := Quotient (orbitRel L J)
  let : Fintype Q := Fintype.ofFinite _
  let A (q : Q) := stabilizer L (Quotient.out q)
  have pn : p.range.Normal := by rw [p.range_eq_top_of_surjective onto]; infer_instance
  have hits (i) : ∃ q, i ∈ live p (A q).normalCore := by
    by_contra! miss
    apply (a i).2
    apply Primitive.records_injective L J
    funext q
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_one,one_mul]
    exact by_contra fun ne => miss q (survives na onto endAt (a i) ne)
  apply (cover T _ hits).trans
  have total : ∑ q : Q, (A q).index = Nat.card J := Primitive.orbit_sum L J
  rw [← total,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro q _
  apply (weighted_transitive degree ch na reduced endAt (A q)).trans
  exact mul_le_mul_of_nonneg_left
    (log_square (by exact_mod_cast (Subgroup.index_pos (H:=A q)))) (by positivity)

end Weighted

theorem plain_permutations [∀ i, IsSimpleGroup (T i)] [Fintype I] {e : I → J}
    [Fintype J] [Nonempty I] {C : ℝ}
    (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (reduced : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    (onto : Function.Surjective e) {A : Subgroup (Equiv.Perm J)}
    (v : Visible T A m (fun _ => True)) :
    weightSum T Set.univ ≤ 1000*C*Fintype.card I := by
  obtain ⟨p,h,l,t⟩ := v.data
  choose u a _ using t
  apply (Weighted.orbits degree ch na reduced h l a J).trans
  rw [Nat.card_eq_fintype_card]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (Nat.cast_le.mpr (Fintype.card_le_of_surjective _ onto)) (Nat.cast_nonneg _) (by positivity)

end BabaiDiameter.LogLog
