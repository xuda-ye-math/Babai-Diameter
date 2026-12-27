import BabaiDiameter.Length.Prior

/-! A soluble image of quasipolynomial order leaves room for two more derived steps. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G H : Type*} [Group G] [Group H] {x : ℝ} {n : ℕ}

theorem Prior.small (p : Prior x) (lo : 2 ≤ n) (hi : (n:ℝ) ≤ 1+2*x)
    [Finite H] [Group.IsSolvable H] (size : log (Nat.card H) ≤ 10 * log n ^ 2) :
    ∃ i : ℕ, Subgroup.derivedSeries H i = ⊥ ∧ i+2 ≤ allowance n := by
  have np := two lo
  have nn : 0 ≤ log n := by linarith
  have pos := card_log H
  by_cases big : 1000 < log n
  · have small := suborder big
    rw [exp_log (Nat.cast_pos.mpr (by omega))] at small
    have lt : log (Nat.card H) < x := by linarith only [small,hi,size]
    refine ⟨_,p.apply H lt,?_⟩
    have u := double_log big pos size
    have a : 0 ≤ log (1+log (Nat.card H)) := log_nonneg (by linarith)
    unfold allowance total
    rw [Nat.le_floor_iff (by positivity),Nat.cast_add,Nat.cast_ofNat]
    linarith only [big,u,Nat.floor_le
      (show 0 ≤ 10^6*(1+log (1+log (Nat.card H))) from by positivity)]
  · refine ⟨⌈2*log (Nat.card H)⌉₊,crude (Nat.le_ceil _),?_⟩
    unfold allowance
    rw [Nat.le_floor_iff (by positivity),Nat.cast_add,Nat.cast_ofNat]
    linarith only [np,size,mul_le_mul_of_nonneg_left (not_lt.mp big) nn,
      Nat.ceil_lt_add_one (show 0 ≤ 2*log (Nat.card H) by positivity)]

theorem image_kernel (f : G →* H) {i : ℕ} (h : Subgroup.derivedSeries f.range i = ⊥) :
    Subgroup.derivedSeries G i ≤ f.ker := by
  rw [← f.ker_rangeRestrict,← Subgroup.map_eq_bot_iff,
    Subgroup.map_derivedSeries_eq f.rangeRestrict_surjective,h]


end BabaiDiameter.Length
