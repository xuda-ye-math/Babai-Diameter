import BabaiDiameter.Uniform.Powers

/-! Converting rank and field inequalities into the logarithmic degree estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

theorem compare {m : ℕ} (mp : 0 < m) (hq : 2 ≤ q)
    (size : m ≤ q^(a*n^2)) (small : q^n ≤ (2*d)^b) :
    log m ≤ 2 * (a:ℝ) * b^2 * log (2*d)^2 := by
  have pos : 0 < q := by omega
  have h : 1/2 ≤ log q := Vtlean.NonVN.half_le_log_two.trans
    (log_le_log (by norm_num) (by exact_mod_cast hq))
  have c := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr size)
  have s := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr small)
  push_cast at c s
  rw [log_pow] at c
  rw [log_pow,log_pow] at s
  push_cast at c
  have hp : 0 ≤ log q := by linarith
  calc
    _ ≤ (a:ℝ)*n^2 * log q := c
    _ ≤ (a:ℝ)*n^2 * log q * (2 * log q) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = 2 * (a:ℝ) * (n * log q)^2 := by ring
    _ ≤ 2 * (a:ℝ) * (b * log (2*d))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s _) (by positivity)
    _ = _ := by ring

def Growth (G : Type*) [Group G] (n q : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → Sections.Degree G (2*d^2) → q^n ≤ (2*d)^12

end BabaiDiameter.Uniform
