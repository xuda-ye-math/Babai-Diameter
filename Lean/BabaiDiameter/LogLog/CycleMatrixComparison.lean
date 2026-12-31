import BabaiDiameter.LogLog.CycleMatrixBounds

/-! Compare the reference cost to both edge costs. Only a lower bound
on each log determinant is required. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {m K n α b v w u l : ℝ}

theorem edge_error (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K)
    (ap : 0 ≤ α) (sa : 1/(100*m^3) ≤ 1-α) (s : α < 1) (nn : 0 ≤ n)
    (trace : |u-n| ≤ m*(n/K^12))
    (edge : 2*α*n-2*m*(n/K^12)-2*m*(2*n/K^20) ≤ w) :
    1/(1-α^2)*(2*u-α*w) ≤ 2*n+8*(n/K^6) := by
  have kp : 0 < K := by linarith only [big]
  obtain ⟨p,f⟩ := boundary big ml mu ap sa s
  obtain ⟨a,c,_⟩ := tolerances big ml mu nn
  have high : u-n ≤ n/K^10 := (abs_le.mp trace).2.trans a
  have lower : 2*α*n-6*(n/K^10) ≤ w := by linarith only [edge,a,c]
  have h : 2*u-α*w-2*n*(1-α^2) ≤ 8*(n/K^10) := by
    linarith only [high,mul_le_mul_of_nonneg_left lower ap,
      mul_le_of_le_one_left (by positivity : 0 ≤ n/K^10) s.le]
  have d := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(1-α^2))).trans
    (mul_le_mul_of_nonneg_right f (by positivity))
  rw [mul_sub,mul_left_comm _ (2*n),one_div_mul_cancel p.ne',mul_one] at d
  have eq : K^4*(8*(n/K^10)) = 8*(n/K^6) := by field_simp
  rw [eq] at d
  linarith only [d]

theorem combine (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K) (nn : 0 ≤ n)
    (hb : |b| ≤ 20*log m) (gain : 2*log m/m ≤ -log (1-α^2)-b)
    (trace : |u-n| ≤ m*(n/K^12)) (logdet : -n*b-m*(20*log m)*(n/K^12) ≤ l)
    (price : v ≤ 2*n+8*(n/K^6)) :
    u-n-l ≤ 50*n*log m ∧
      n*log m/m ≤ u+n+l - n*log (1-α^2)-v := by
  have kp : 1 ≤ K := by linarith only [big]
  have p := zero_lt_one.trans_le kp
  obtain ⟨a,_,c⟩ := tolerances big ml mu nn
  have bounds := abs_le.mp (trace.trans a)
  have lo : -n*b-n/K^8 ≤ l := by linarith only [c,logdet]
  constructor
  · have h (i : ℕ) : n/K^i ≤ n :=
      div_le_self nn (one_le_pow₀ kp)
    linarith only [bounds.2,lo,mul_le_mul_of_nonneg_left (abs_le.mp hb).2 nn,
      mul_le_mul_of_nonneg_left (log_floor ml) nn,h 10,h 8,nn]
  have z := mul_le_mul_of_nonneg_left gain nn
  rw [← mul_div_assoc,show n*(2*log m) = 2*(n*log m) by ring,mul_div_assoc] at z
  linarith only [z,price,bounds.1,lo,absorb big ml mu nn]

variable {X Y : Matrix I I ℂ} {P : Matrix I J ℂ} {D : Matrix J J ℂ}

omit [DecidableEq I] [DecidableEq J] in
theorem precision_trace (X : Matrix I I ℂ) (P : Matrix I J ℂ) [DecidableEq J]
    (α : ℝ) (D : Matrix J J ℂ) :
    (trace (precision X P α*D)).re =
      1/(1-α^2)*(D.trace.re-α*(trace ((Pᴴ*X*P)*D)).re) := by
  rw [precision,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
    trace_smul,trace_sub,trace_smul,Complex.smul_re,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,smul_eq_mul]

omit [DecidableEq I] in
theorem compare_cost (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K)
    (ap : 0 ≤ α) (sa : 1/(100*m^3) ≤ 1-α) (s : α < 1)
    (hb : |b| ≤ 20*log m) (gain : 2*log m/m ≤ -log (1-α^2)-b)
    (trace : |D.trace.re-(Fintype.card J:ℝ)| ≤ m*((Fintype.card J:ℝ)/K^12))
    (logdet : -(Fintype.card J:ℝ)*b-m*(20*log m)*((Fintype.card J:ℝ)/K^12) ≤ log D.det.re)
    (edge : 2*α*Fintype.card J-2*m*((Fintype.card J:ℝ)/K^12)-
      2*m*(2*(Fintype.card J:ℝ)/K^20) ≤
      (Matrix.trace ((Pᴴ*X*P)*D)).re + (Matrix.trace ((Pᴴ*Y*P)*D)).re)
    (x : -(Fintype.card J:ℝ)/2*log (1-α^2) ≤ log (precision X P α).det.re)
    (y : -(Fintype.card J:ℝ)/2*log (1-α^2) ≤ log (precision Y P α).det.re) :
    cost D 1 ≤ 50*(Fintype.card J:ℝ)*log m ∧
    (Fintype.card J:ℝ)*log m/m ≤ cost D 1-cost D (precision X P α)-cost D (precision Y P α) := by
  have h := edge_error big ml mu ap sa s (Nat.cast_nonneg _) trace edge
  obtain ⟨u,t⟩ := combine big ml mu (Nat.cast_nonneg _) hb gain trace logdet h
  unfold cost
  rw [Matrix.one_mul,Matrix.det_one,Complex.one_re,log_one,sub_zero,
    precision_trace,precision_trace]
  exact ⟨u,by linarith only [t,x,y]⟩

end Cycle
end BabaiDiameter.LogLog.Quantum
