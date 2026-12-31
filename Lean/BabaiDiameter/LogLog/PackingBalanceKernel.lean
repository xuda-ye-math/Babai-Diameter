import BabaiDiameter.LogLog.PackingBalanceScale
import BabaiDiameter.LogLog.PackingBalanceMask

/-! Gaussian row comparisons for nearby centers and for pairs of close distances. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} {k N : ℝ} {ρ : I → I → ℝ}

def kernel (ρ : I → I → ℝ) (k : ℝ) (i j : I) := exp (-(ρ i j)^2*k^80)

theorem diag (refl : ∀ i, ρ i i = 0) (k : ℝ) (i : I) : kernel ρ k i i = 1 := by
  simp [kernel,refl]

theorem balanced [Fintype I] (p : Law I) (pp : ∀ i, 0 < p.mass i)
    (refl : ∀ i, ρ i i = 0) (symm : ∀ i j, ρ i j = ρ j i) (k : ℝ) :
    ∃ b, Balanced p (kernel ρ k) b := by
  have nn (i j : I) : 0 ≤ kernel ρ k i j := (exp_pos _).le
  have s (i j : I) : kernel ρ k i j = kernel ρ k j i := by unfold kernel; rw [symm]
  obtain ⟨b,pos,eq⟩ := scale p _ pp nn (diag refl k) s
  exact ⟨b,nn,s,pos,eq⟩

theorem exp_compare {a b δ : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (ad : a ≤ 2) (bd : b ≤ 2)
    (dp : 0 ≤ δ) (ds : δ ≤ 1) (close : |a-b| * (8*k^80) ≤ δ) :
    exp (-a^2*k^80) ≤ (1+δ) * exp (-b^2*k^80) := by
  have e : exp (δ/2) ≤ 1+δ := by
    have u : δ/2 < 1 := by linarith
    refine (exp_bound_div_one_sub_of_interval (by linarith) u).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-δ/2)]
    linarith only [mul_le_of_le_one_right dp ds]
  have m : (b-a)*(a+b) ≤ |a-b| * 4 := by
    rw [abs_sub_comm]
    exact mul_le_mul (le_abs_self _) (by linarith) (add_nonneg an bn) (abs_nonneg _)
  have s : -a^2*k^80 ≤ δ/2 + -b^2*k^80 := by
    have u := mul_le_mul_of_nonneg_right m (show 0 ≤ k^80 from by positivity)
    linarith only [u,close]
  refine (exp_le_exp.mpr s).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right e (exp_pos _).le

theorem near_rows (big : 10^30 ≤ k) (nn : ∀ i j, 0 ≤ ρ i j) (symm : ∀ i j, ρ i j = ρ j i)
    (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l) (diam : ∀ i j, ρ i j ≤ 2) {i j : I}
    (close : ρ i j ≤ 1/k^81) (l : I) : kernel ρ k j l ≤ 2*kernel ρ k i l := by
  have kp : 0 < k := by linarith only [big]
  have abs : |ρ j l - ρ i l| ≤ 1/k^81 := by
    have h := tri j i l
    rw [symm j i] at h
    exact abs_le.mpr ⟨by linarith only [tri i j l,close],by linarith only [h,close]⟩
  have h := exp_compare (k := k) (nn j l) (nn i l) (diam j l) (diam i l) zero_le_one le_rfl
  rw [one_add_one_eq_two] at h
  apply h
  refine (mul_le_mul_of_nonneg_right abs (by positivity : 0 ≤ 8*k^80)).trans ?_
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (pow_pos kp _),one_mul,pow_succ k 80]
  rw [mul_comm 8]
  exact mul_le_mul_of_nonneg_left (by linarith only [big]) (pow_pos kp _).le

end BabaiDiameter.LogLog.Packing.Balance
