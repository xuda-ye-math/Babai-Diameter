import BabaiDiameter.LogLog.PackingBalanceMask

/-! Local mass bounds from a balanced positive semidefinite kernel. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} {p : Law I} {Q : I → I → ℝ} {b : I → ℝ}

def score (x : ℝ) := 1/x^2

theorem local_small (h : Balanced p Q b) (diag : ∀ i, Q i i = 1) (i : I)
    (R : I → Prop) (rows : ∀ j, R j → ∀ l, Q j l ≤ 2*Q i l) :
    p.pr R ≤ 4 * score (b i) := by
  have scale (j : I) (hj : R j) : b i ≤ 2*b j := by
    have e : p.ex (fun l => Q j l * b l) ≤ 2*p.ex (fun l => Q i l * b l) := by
      rw [← Law.ex_const_mul]
      apply Law.ex_mono
      intro l
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rows j hj l) (h.pos _).le
    calc
      _ = b i * (b j * p.ex (fun l => Q j l * b l)) := by rw [h.eq,mul_one]
      _ ≤ b i * (b j * (2*p.ex (fun l => Q i l * b l))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (h.pos j).le) (h.pos i).le
      _ = 2*b j * (b i * p.ex (fun l => Q i l * b l)) := by ring
      _ = _ := by rw [h.eq,mul_one]
  have e (j : I) : (if R j then (1:ℝ) else 0)*b i ≤ 4 * (Q i j * b j) := by
    have np := mul_nonneg (h.nn i j) (h.pos j).le
    by_cases hj : R j
    · rw [ite_eq_left hj,one_mul]
      have near := rows j hj j
      rw [diag j] at near
      linarith only [scale j hj,mul_le_mul_of_nonneg_right near (h.pos j).le]
    · rw [ite_eq_right hj,zero_mul]
      exact mul_nonneg (by norm_num) np
  have le := p.ex_mono e
  rw [Law.ex_mul_const,Law.ex_const_mul,← Law.pr_eq] at le
  rw [score,mul_one_div,le_div_iff₀ (pow_pos (h.pos i) _),sq,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right le (h.pos _).le).trans ?_
  rw [mul_assoc,mul_comm _ (b i),h.eq,mul_one]

variable [Fintype I]

theorem sum_scale (h : Balanced p Q b) (diag : ∀ i, Q i i = 1) :
    p.ex b ≤ Fintype.card I := by
  rw [Law.ex_eq_sum_mass]
  calc
    _ ≤ ∑ _ : I, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rcases le_total (b i) 1 with small|large
      · exact (mul_le_of_le_one_right (p.mass_nonneg _) small).trans (p.mass_le_one i)
      have e := p.mass_mul_le_ex (φ := fun j => Q i j * b j)
        (fun j => mul_nonneg (h.nn i j) (h.pos j).le) i
      rw [diag i,one_mul] at e
      exact e.trans ((le_mul_of_one_le_left
        (p.ex_nonneg _ (fun j => mul_nonneg (h.nn i j) (h.pos j).le)) large).trans
          (h.eq i).le)
    _ = _ := by simp

theorem local_large (h : Balanced p Q b) (pp : ∀ i, 0 < p.mass i)
    (diag : ∀ i, Q i i = 1) (good : psd Q) (i : I) (R : I → Prop) {t : ℝ}
    (tp : 0 ≤ t) (tail : ∀ j, ¬ R j → Q i j ≤ t) :
    score (b i) ≤ 2*p.pr R + 2*(t*Fintype.card I)^2 := by
  let s := p.ex (fun j => Q i j * mask R b j)
  let v := p.ex (fun j => Q i j * mask (fun j => ¬ R j) b j)
  have first : s^2 ≤ p.pr R :=
    (coordinate p pp h.symm diag good i (mask R b)).trans (masked h R)
  have vp : 0 ≤ v := by
    apply Law.ex_nonneg
    intro j
    apply mul_nonneg (h.nn i j)
    unfold mask
    split
    · exact (h.pos _).le
    · exact le_rfl
  have upper : v ≤ t * Fintype.card I := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_scale h diag) tp)
    rw [← Law.ex_const_mul]
    apply Law.ex_mono
    intro j
    by_cases hj : R j
    · simp only [mask,hj,not_true_eq_false,↓reduceIte,mul_zero]
      exact mul_nonneg tp (h.pos _).le
    · simp only [mask,hj,not_false_eq_true,↓reduceIte]
      exact mul_le_mul_of_nonneg_right (tail j hj) (h.pos _).le
  have total : s + v = 1/b i := by
    rw [eq_div_iff (h.pos _).ne',mul_comm,mul_add]
    exact spill_sum h R i
  have eq : score (b i) = (s+v)^2 := by rw [total,div_pow,one_pow,score]
  rw [eq]
  linarith only [first,pow_le_pow_left₀ vp upper 2,sq_nonneg (s-v)]

end BabaiDiameter.LogLog.Packing.Balance
