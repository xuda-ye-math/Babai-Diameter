import BabaiDiameter.LogLog.DepthSelect
import BabaiDiameter.LogLog.DepthPrune

/-! After the entropy selection, prune light records. Both remaining
cells have controlled logarithmic loss relative to the same selected
table, so the bound on missed images survives every change of coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real

theorem extension {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
    [DecidableEq J] [Nonempty J] (σ : α → Equiv.Perm J)
    (w : J → ℝ) (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (B : Finset α) (n : ℕ) {P : ℝ} (lo : 10 ≤ P) (dim : (Fintype.card J:ℝ) ≤ P)
    (large : (Real.log P)^9 ≤ Real.log (B.card:ℝ)) :
    let k := Real.log P
    let β := Real.log (B.card:ℝ)
    ∃ E : Finset α, E ⊆ B ∧ E.Nonempty ∧ (1-3/k^9)*β ≤ Real.log (E.card:ℝ) ∧
      ∀ g : Equiv.Perm J, (∀ j, w (g j) = w j) →
      ∀ u v : List (J × J), u.length ≤ n → v.length ≤ n →
        (cell σ E u).Nonempty → (cell σ E v).Nonempty →
        (∑ y, if (∃ x ∈ cell σ E u, ∃ x' ∈ cell σ E v,
          σ x (g⁻¹ y) = σ x' (g⁻¹ y)) then 0 else w y) ≤ 8*(1+(n:ℝ))*k^11/β := by
  intro k β
  have kp : 0 < k := log_pos (by linarith only [lo])
  have bp : 0 < β := (pow_pos kp 9).trans_le large
  have ne : B.Nonempty := by
    by_contra h
    simp [β,Finset.not_nonempty_iff_eq_empty.mp h] at bp
  let μ := β/k^10
  have mp : 0 < μ := div_pos bp (pow_pos kp _)
  obtain ⟨A,ab,an,size,compare⟩ := select_table σ w nn mass B ne mp
  obtain ⟨E,ea,en,half,cells⟩ := prune σ A an n lo dim
  refine ⟨E,ea.trans ab,en,?_,?_⟩
  · have logd : log (Fintype.card J) ≤ k := log_le_log (Nat.cast_pos.mpr Fintype.card_pos) dim
    have cost := mul_le_mul_of_nonneg_left logd mp.le
    have one : 1 ≤ β/k^9 := (one_le_div (pow_pos kp 9)).mpr large
    have id : μ*k = β/k^9 := by unfold μ; field_simp
    have two : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    change β - μ * log (Fintype.card J) ≤ _ at size
    rw [show (1-3/k^9)*β = β - 3*(β/k^9) by ring]
    linarith only [cost,one,id,two,size,half]
  intro g fixed u v ul vl un vn
  have inc (r : List (J × J)) : cell σ E r ⊆ A :=
    fun _ h => ea (mem_cell.mp h).1
  have loss (r : List (J × J)) (len : r.length ≤ n) (h : (cell σ E r).Nonempty) :
      log (A.card:ℝ) - log ((cell σ E r).card:ℝ) ≤ 4*(1+(n:ℝ))*k := by
    apply (cells r len h).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.mpr len) _) (by norm_num)) kp.le
  have test := (compare _ _ (inc u) (inc v) un vn).trans
    (add_le_add (loss u ul un) (loss v vl vn))
  have change_of_variables :
      (∑ y, if (∃ x ∈ cell σ E u, ∃ x' ∈ cell σ E v, σ x (g⁻¹ y) = σ x' (g⁻¹ y))
        then 0 else w y) = Selection.missed σ w (cell σ E u) (cell σ E v) := by
    symm
    apply Fintype.sum_equiv g
    intro i
    rw [fixed,← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply]
  rw [change_of_variables,← mul_le_mul_iff_right₀ mp]
  apply test.trans_eq
  unfold μ
  field_simp
  ring

end BabaiDiameter.LogLog.Depth
