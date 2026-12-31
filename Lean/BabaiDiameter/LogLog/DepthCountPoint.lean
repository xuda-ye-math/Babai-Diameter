import BabaiDiameter.LogLog.DepthPrune

/-! Select one point where every required extension is possible. The
score adds the number of fixed permutations to a penalty of the full
population for each failed extension. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real Finset

namespace Eliminate

variable {J : Type} [Fintype J] [DecidableEq J]

def retain (Z : Finset (Equiv.Perm J)) (y : J) := Z.filter fun z => z y = y

theorem fixed_mass (w : J → ℝ) (mass : ∑ y, w y = 1) (Z : Finset (Equiv.Perm J))
    (move : ∀ z ∈ Z, 1/10 ≤ ∑ y, if z y = y then 0 else w y) :
    ∑ y, w y * ((retain Z y).card:ℝ) ≤ Z.card * (9/10:ℝ) := by
  calc
    _ = ∑ z ∈ Z, ∑ y, if z y = y then w y else 0 := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro y _
      rw [retain,← sum_boole,mul_sum]
      simp only [mul_ite,mul_one,mul_zero]
    _ ≤ ∑ _z ∈ Z, (9/10:ℝ) := by
      apply sum_le_sum
      intro z hz
      have total : (∑ y, if z y = y then w y else 0) +
          (∑ y, if z y = y then 0 else w y) = 1 := by
        rw [← sum_add_distrib,← mass]
        exact sum_congr rfl fun y _ => by split <;> simp
      linarith only [total,move z hz]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem point {Λ : Type} (w : J → ℝ) (nn : ∀ y, 0 ≤ w y) (mass : ∑ y, w y = 1)
    (D : Finset Λ) (R : Λ → J → Prop) [∀ l y, Decidable (R l y)]
    {ζ : ℝ} (tiny : (D.card:ℝ)*ζ ≤ 1/20)
    (cost : ∀ l ∈ D, (∑ y, if R l y then 0 else w y) ≤ ζ)
    (Z : Finset (Equiv.Perm J)) (ne : Z.Nonempty)
    (move : ∀ z ∈ Z, 1/10 ≤ ∑ y, if z y = y then 0 else w y) :
    ∃ y, (∀ l ∈ D, R l y) ∧ ((retain Z y).card:ℝ) ≤ 19/20 * Z.card := by
  let miss (y : J) := ∑ l ∈ D, if R l y then (0:ℝ) else 1
  have mn (y) : 0 ≤ miss y := sum_nonneg fun _ _ => by split <;> norm_num
  have bad : ∑ y, w y * miss y ≤ 1/20 := by
    unfold miss
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_comm]
    apply (sum_le_sum cost).trans
    rw [sum_const,nsmul_eq_mul]
    exact tiny
  let f (y : J) := ((retain Z y).card:ℝ) + miss y * Z.card
  have avg : ∑ y, w y * f y ≤ 19/20 * Z.card := by
    unfold f
    simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
    linarith only [fixed_mass w mass Z move,mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg Z.card)]
  obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero (mass.symm ▸ one_ne_zero : ∑ y, w y ≠ 0)
  obtain ⟨h,_,minimum⟩ := univ.exists_min_image f ⟨y,hy⟩
  have low : f h ≤ 19/20 * Z.card := calc
    _ = ∑ y, w y * f h := by rw [← sum_mul,mass,one_mul]
    _ ≤ ∑ y, w y * f y := sum_le_sum fun y mem =>
      mul_le_mul_of_nonneg_left (minimum y mem) (nn y)
    _ ≤ _ := avg
  unfold f at low
  refine ⟨h,?_,by linarith only [low,mul_nonneg (mn h) (Nat.cast_nonneg Z.card)]⟩
  intro l hl
  by_contra no
  have costOne : 1 ≤ miss h := by
    unfold miss
    apply le_trans _ (single_le_sum (fun j _ => by split <;> norm_num) hl)
    rw [ite_eq_right no]
  have zp : 0 < (Z.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  linarith only [zp,low,Nat.cast_nonneg (α:=ℝ) (retain Z h).card,
    mul_le_mul_of_nonneg_right costOne zp.le]

theorem charge {u v : ℝ} (pos : 0 < u) (le : u ≤ 19/20*v) : log u + 1/20 ≤ log v := by
  have vp : 0 < v := by linarith
  have h := log_le_sub_one_of_pos (div_pos pos vp)
  rw [Real.log_div pos.ne' vp.ne'] at h
  linarith only [h,(div_le_iff₀ vp).mpr le]

end Eliminate
end BabaiDiameter.LogLog.Depth
