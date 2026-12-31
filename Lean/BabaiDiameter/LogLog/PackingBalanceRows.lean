import BabaiDiameter.LogLog.PackingBalanceMask
import BabaiDiameter.LogLog.PackingBalanceRatio

/-! Comparing two balanced kernels on the good pairs of a coupling. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {X : Type} {ν : Law X} {P Q : X → X → ℝ} {u v : X → ℝ} {h δ : ℝ}

def row (ν : Law X) (P : X → X → ℝ) (R : X → Prop) (i : X) (u v : X → ℝ) :=
  mask R u i * ν.ex (fun j => P i j * mask R v j)

def Rel (P Q : X → X → ℝ) (R : X → Prop) (δ : ℝ) :=
  ∀ i j, R i → R j → P i j ≤ (1+δ)*Q i j

variable {R : X → Prop}

private theorem compare (rel : Rel P Q R δ) (up : ∀ i, 0 < u i) (vp : ∀ i, 0 < v i)
    (i : X) : row ν P R i u v ≤ (1+δ)*row ν Q R i u v := by
  by_cases hi : R i
  · unfold row
    rw [show mask R u i = u i by simp [mask,hi],mul_left_comm (1+δ)]
    apply mul_le_mul_of_nonneg_left _ (up i).le
    rw [← Law.ex_const_mul]
    apply Law.ex_mono
    intro j
    by_cases hj : R j
    · rw [show mask R v j = v j by simp [mask,hj],← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rel i j hi hj) (vp j).le
    · simp [mask,hj]
  · simp [row,mask,hi]

theorem compare_form (rel : Rel P Q R δ) (dp : 0 ≤ δ) (b : Balanced ν Q v) :
    form ν P (mask R v) (mask R v) ≤ 1+δ := by
  have h := ν.ex_mono (compare (ν := ν) rel b.pos b.pos)
  rw [Law.ex_const_mul] at h
  exact h.trans (mul_le_of_le_one_right (add_nonneg zero_le_one dp)
    ((masked b R).trans (ν.pr_le_one _)))

private theorem row_ratio (b : Balanced ν Q v) {i : X} (hi : R i) :
    u i / v i * (1 - spill ν Q v R i) = row ν Q R i u v := by
  rw [← eq_sub_iff_add_eq.mpr (spill_sum b R i),← mul_assoc,div_mul_cancel₀ _ (b.pos i).ne']
  simp [row,mask,hi]

private theorem nonneg_row (nn : ∀ i j, 0 ≤ P i j) (up : ∀ i, 0 < u i)
    (vp : ∀ i, 0 < v i) (i : X) : 0 ≤ row ν P R i u v := by
  unfold row
  have nn' {w : X → ℝ} (pos : ∀ j, 0 < w j) (j : X) : 0 ≤ mask R w j := by
    unfold mask
    split
    · exact (pos j).le
    · exact le_rfl
  apply mul_nonneg (nn' up _)
  exact Law.ex_nonneg _ _ (fun j => mul_nonneg (nn _ _) (nn' vp j))

theorem point_bound (a : Balanced ν P u) (b : Balanced ν Q v)
    (rel : Rel Q P R δ) (dp : 0 ≤ δ) (hp : 0 ≤ h) (hs : h ≤ 1) (i : X) :
    2 + h^2/2 * (if ¬ (R i ∧ Near h (u i) (v i)) then 1 else 0) ≤
    (1+δ)*(row ν P R i u v + row ν P R i v u) +
      3*(spill ν P u R i + spill ν Q v R i) + 3 * (if ¬ R i then 1 else 0) := by
  have low := spill_nonneg a R i
  have low' := spill_nonneg b R i
  have ap := nonneg_row (ν := ν) (R := R) a.nn a.pos b.pos i
  have bp := nonneg_row (ν := ν) (R := R) a.nn b.pos a.pos i
  have cap : 2 + h^2/2 ≤ 3 := by nlinarith only [mul_self_le_mul_self hp hs]
  by_cases hi : R i
  · simp only [hi,true_and,not_true_eq_false,↓reduceIte,mul_zero,add_zero]
    refine gap_loss (a.pos i) (b.pos i) low low' ?_ dp (gap (a.pos i) (b.pos i) hp hs) ?_
      (row_ratio a hi).le ap bp
    · split <;> linarith only [cap]
    · rw [row_ratio b hi]
      exact compare rel a.pos b.pos i
  · simp only [hi,false_and,not_false_eq_true,↓reduceIte,mul_one]
    linarith only [cap,mul_nonneg (add_nonneg zero_le_one dp) (add_nonneg ap bp),low,low']

end BabaiDiameter.LogLog.Packing.Balance
