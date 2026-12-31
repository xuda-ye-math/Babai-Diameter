import BabaiDiameter.LogLog.WeightedActive

/-! Two sums over a direct decomposition. Faithfulness guarantees that each chosen
element moves at least one summand. A uniform displacement bound also allows us
to weight each summand by its dimension. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Weighted
open Real Summands Finset
open scoped Classical

variable {G I J ι : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {σ : UnitaryRep G I} {d : J → ℕ} {τ : ∀ j, UnitaryRep G (Fin (d j))}
  {U : ∀ j, Matrix I (Fin (d j)) ℂ} {C : ℝ} {L : Finset ι} {w : ι → ℝ} {x : ι → G}

theorem sum_plain (ch : 1 ≤ C) (h : σ.IsDecomposition τ U)
    (irr : ∀ j, (τ j).IsIrreducible) (inj : Function.Injective σ)
    (wn : ∀ i, 0 ≤ w i) (ne : ∀ i ∈ L, x i ≠ 1)
    (bound : ∀ j, ∑ i ∈ L with τ j (x i) ≠ 1, w i ≤ 100*C*log (2*d j)^2) :
    ∑ i ∈ L, w i ≤ 10000*C*Fintype.card I := by
  have hits (i) (hi : i ∈ L) : ∃ j, τ j (x i) ≠ 1 := by
    by_contra! fixed
    apply ne i hi
    apply inj
    rw [map_one,h.apply_eq]
    simpa only [fixed,Matrix.mul_one] using h.complete
  have le (i) (hi : i ∈ L) : w i ≤ ∑ j, if τ j (x i) ≠ 1 then w i else 0 := by
    obtain ⟨j,hj⟩ := hits i hi
    refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (wn i) le_rfl) (mem_univ j))
    rw [ite_eq_left hj]
  refine (sum_le_sum le).trans ?_
  rw [sum_comm,dimensions h,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter]
  apply (bound j).trans
  have pos : (1:ℝ) ≤ d j := by
    have t := (irr j).card_pos
    rw [Fintype.card_fin] at t
    exact_mod_cast t
  have k := log_square (show (1:ℝ) ≤ 2 * d j by linarith only [pos])
  linarith only [mul_le_mul_of_nonneg_left k (zero_le_one.trans ch),
    mul_nonneg (zero_le_one.trans ch) (Nat.cast_nonneg (α:=ℝ) (d j))]

theorem sum_displacement (ch : 1 ≤ C) (h : σ.IsDecomposition τ U)
    (irr : ∀ j, (τ j).IsIrreducible) (wn : ∀ i, 0 ≤ w i)
    (bound : ∀ j, ∑ i ∈ L with τ j (x i) ≠ 1, w i ≤ 100*C*log (2*d j)^2)
    {b : ℝ} (lo : ∀ i ∈ L, b ≤ 4 * (σ (x i) - 1).frobeniusNorm ^ 2) :
    (∑ i ∈ L, w i) * b ≤ 10000*C*Fintype.card I*log (2*Fintype.card I)^2 := by
  let r := log (2*Fintype.card I)^2
  have share (j : J) (_ : j ∈ univ) :
      ∑ i ∈ L, w i * (4 * (τ j (x i) - 1).frobeniusNorm ^ 2) ≤ 10000*C*r*d j := by
    have pos : (1:ℝ) ≤ d j := by
      have t := (irr j).card_pos
      rw [Fintype.card_fin] at t
      exact_mod_cast t
    have le : (d j:ℝ) ≤ Fintype.card I := by
      rw [dimensions h]
      exact Nat.cast_le.mpr (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have k : log (2*d j)^2 ≤ r := pow_le_pow_left₀ (log_nonneg (by linarith only [pos]))
      (log_le_log (by positivity) (by linarith only [le])) _
    have cap := (bound j).trans (mul_le_mul_of_nonneg_left k (by positivity))
    let A := L.filter fun i => τ j (x i) ≠ 1
    have eq : ∑ i ∈ L, w i * (4 * (τ j (x i) - 1).frobeniusNorm ^ 2) =
        ∑ i ∈ A, w i * (4 * (τ j (x i) - 1).frobeniusNorm ^ 2) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi ha
      have t : τ j (x i) = 1 := by_contra (fun c => ha (mem_filter.mpr ⟨hi,c⟩))
      rw [t,sub_self,Matrix.frobeniusNorm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
    rw [eq]
    have term (i) (_ : i ∈ A) : w i * (4 * (τ j (x i) - 1).frobeniusNorm ^ 2) ≤
        w i * (4 * (4 * d j)) := by
      have t := four (τ j) (x i)
      rw [Fintype.card_fin] at t
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (by norm_num)) (wn i)
    apply (sum_le_sum term).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right cap (by positivity)).trans
    have rn : 0 ≤ r := sq_nonneg _
    linarith only [show 0 ≤ C*r*d j by positivity]
  rw [sum_mul]
  apply (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (lo i hi) (wn i)).trans
  simp_rw [Summands.displacement h,mul_sum]
  rw [sum_comm]
  have t := sum_le_sum (s:=univ) share
  rw [← mul_sum,← Nat.cast_sum,← dimensions h] at t
  exact t.trans_eq (by unfold r; ring)

end BabaiDiameter.LogLog.Weighted
