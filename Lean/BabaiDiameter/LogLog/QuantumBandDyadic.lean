import BabaiDiameter.LogLog.QuantumPlateau

/-! At some dyadic level v the count above v, multiplied by v, pays
for the reciprocal logarithmic loss. The zero eigenvalues never enter
the estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Band

variable {ι : Type} [Fintype ι] {d L K : ℝ}

theorem dyadic_total (v : ℝ) (n : ℕ) :
    v + (∑ j ∈ range n, v*2^j) = v*2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,ih,pow_succ]
    ring

theorem dyadic {v x : ℝ} (vp : 0 < v) (n : ℕ) (h : x ≤ v*2^n) :
    x ≤ (if x ≠ 0 then v else 0) + ∑ j ∈ range n, if v*2^j ≤ x then v*2^j else 0 := by
  by_cases e : x = 0
  · rw [ite_eq_right (not_not.mpr e),zero_add,e]
    exact sum_nonneg fun _ _ => by split <;> positivity
  rw [ite_eq_left e]
  induction n with
  | zero => simpa only [sum_range_zero,pow_zero,mul_one,add_zero] using h
  | succ n ih =>
    by_cases test : v*2^n ≤ x
    · have eq : (∑ j ∈ range (n+1), if v*2^j ≤ x then v*2^j else 0) =
          ∑ j ∈ range (n+1), v*2^j := by
        apply sum_congr rfl
        intro j hj
        exact ite_eq_left ((mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ (mem_range.mp hj)))
          vp.le).trans test)
      rwa [eq,dyadic_total]
    rw [sum_range_succ,ite_eq_right test,add_zero]
    exact ih (le_of_not_ge test)

theorem levels (lp : 1 ≤ L) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ 3*(1+log L) ∧ 2*L ≤ (2:ℝ)^n := by
  let n := ⌈2*(1+log L)⌉₊
  have p := log_nonneg lp
  have low : 2*(1+log L) ≤ (n:ℝ) := Nat.le_ceil _
  have np : 0 < (n:ℝ) := by linarith only [p,low]
  refine ⟨n,Nat.cast_pos.mp np,?_,?_⟩
  · apply (Nat.ceil_lt_add_one (by linarith only [p] : 0 ≤ 2*(1+log L))).le.trans
    linarith only [p]
  have lp' := zero_lt_one.trans_le lp
  have lo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at lo
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) lp'.ne',log_pow]
  linarith only [low,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left lo np.le]

def above (a : ι → ℝ) (v : ℝ) := (univ.filter fun i => v ≤ a i).card

theorem mass (a : ι → ℝ) (sum : ∑ i, a i = 1)
    (rank : ((univ.filter fun i => a i ≠ 0).card:ℝ) ≤ d)
    (dp : 1 ≤ d) (lp : 1 ≤ L) (cap : ∀ i, d*a i ≤ L) :
    ∃ v : ℝ, 0 < v ∧ 1 ≤ 6*(1+log L)*v*(above a v:ℝ) := by
  obtain ⟨n,np,nh,room⟩ := levels lp
  let w := 1/(2*d)
  have pd := zero_lt_one.trans_le dp
  have wp : 0 < w := by unfold w; positivity
  have hi (i : ι) : a i ≤ w*2^n := by
    unfold w
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith only [cap i,room]
  have total := sum_le_sum (s:=univ) fun i _ => dyadic wp n (hi i)
  rw [sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_comm] at total
  have count (j : ℕ) : (∑ i, if w*2^j ≤ a i then w*2^j else 0) =
      w*2^j * (above a (w*2^j):ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [count] at total
  let cost (j : ℕ) := w*2^j * (above a (w*2^j):ℝ)
  obtain ⟨j,_,best⟩ := (range n).exists_max_image cost (nonempty_range_iff.mpr np.ne')
  have t := sum_le_card_nsmul (range n) cost (cost j) best
  rw [card_range,nsmul_eq_mul] at t
  have h : ((univ.filter fun i => a i ≠ 0).card:ℝ) * w ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_right rank wp.le).trans_eq
    unfold w
    field_simp
  have q := t.trans (mul_le_mul_of_nonneg_right nh (by unfold cost; positivity))
  refine ⟨w*2^j,by positivity,?_⟩
  unfold cost at q
  linarith only [q,total,h]

end Band
end BabaiDiameter.LogLog.Quantum
