import BabaiDiameter.Walk.Convolution

/-! Geometric walks on finite groups. The walk length is unbounded, while
the endpoint law has finite support. Both renewal equations are exact. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset
variable {G : Type*} [Group G] {a : ℝ}

noncomputable def survival (a : ℝ) := 1 - 1/a
noncomputable def lengthWeight (a : ℝ) (n : ℕ) := 1/a * survival a ^ n

theorem survival_pos (ha : 1 < a) : 0 < survival a := by
  unfold survival
  have pa : 0 < a := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ pa).mpr (by linarith))

theorem survival_lt (ha : 1 < a) : survival a < 1 :=
  sub_lt_self _ (one_div_pos.mpr (by linarith))

theorem lengthWeight_nonneg (ha : 1 < a) (n : ℕ) : 0 ≤ lengthWeight a n :=
  mul_nonneg (one_div_pos.mpr (by linarith : 0 < a)).le (pow_nonneg (survival_pos ha).le n)

theorem lengthWeight_sum (ha : 1 < a) : HasSum (lengthWeight a) 1 := by
  have pa : 0 < a := by linarith
  have h := (hasSum_geometric_of_lt_one (survival_pos ha).le (survival_lt ha)).mul_left (1/a)
  rw [show 1 - survival a = 1/a by unfold survival; ring, mul_inv_cancel₀ (by positivity)] at h
  exact h

theorem lengthWeight_add (a : ℝ) (k n : ℕ) :
    lengthWeight a (n+k) = survival a^k * lengthWeight a n := by
  unfold lengthWeight
  rw [pow_add]
  ring

theorem lengthWeight_tail (ha : 1 < a) (k : ℕ) :
    HasSum (fun n => lengthWeight a (n+k)) (survival a ^ k) := by
  simpa only [mul_one, ← lengthWeight_add] using (lengthWeight_sum ha).mul_left (survival a^k)

theorem lengthWeight_exp (ha : 1 < a) (k : ℕ) :
    survival a^k ≤ Real.exp (-(k:ℝ)/a) := by
  rw [show -(k:ℝ)/a = k * (-(1/a)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (survival_pos ha).le (Real.one_sub_le_exp_neg _) k

variable (σ : Law G)

theorem walk_summable (ha : 1 < a) (x : G) :
    Summable (fun n => lengthWeight a n * (steps σ n).mass x) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (lengthWeight_nonneg ha n)
    (Law.mass_nonneg _ _)) (fun n => mul_le_of_le_one_right (lengthWeight_nonneg ha n)
      (Law.mass_le_one _ _)) (lengthWeight_sum ha).summable

variable [Fintype G]

noncomputable def geometric (ha : 1 < a) : Law G := by
  refine Law.ofMass (fun x => ∑' n, lengthWeight a n * (steps σ n).mass x)
    (fun _ => tsum_nonneg fun n => mul_nonneg (lengthWeight_nonneg ha n)
      (Law.mass_nonneg _ _)) ?_
  have s := hasSum_sum (s := univ)
    (f := fun x n => lengthWeight a n * (steps σ n).mass x)
    (fun x _ => (walk_summable σ ha x).hasSum)
  simp only [← mul_sum,Law.sum_mass,mul_one] at s
  exact s.unique (lengthWeight_sum ha)

theorem mass_geometric (ha : 1 < a) (x : G) :
    HasSum (fun n => lengthWeight a n * (steps σ n).mass x) ((geometric σ ha).mass x) := by
  rw [geometric,Law.mass_ofMass]
  exact (walk_summable σ ha x).hasSum

theorem ex_geometric (ha : 1 < a) (f : G → ℝ) :
    HasSum (fun n => lengthWeight a n * (steps σ n).ex f) ((geometric σ ha).ex f) := by
  rw [Law.ex_eq_sum_mass]
  have h := hasSum_sum (s := univ)
    (f := fun x n => lengthWeight a n * (steps σ n).mass x * f x)
    (fun x _ => (mass_geometric σ ha x).mul_right (f x))
  exact h.congr_fun (by intro n; simp only [Law.ex_eq_sum_mass,mul_sum,mul_assoc])

theorem geometric_renewal (ha : 1 < a) (f : G → ℝ) :
    (geometric σ ha).ex f =
      (1/a)*f 1 + survival a * (convolve σ (geometric σ ha)).ex f := by
  rw [ex_convolve_right]
  have tail := (ex_geometric σ ha (fun b => σ.ex fun s => f (s*b))).mul_left (survival a)
  have eq := ((hasSum_nat_add_iff' 1).mpr (ex_geometric σ ha f)).unique
    (tail.congr_fun (g := fun n => lengthWeight a (n+1) * (steps σ (n+1)).ex f) (by
      intro n
      rw [lengthWeight_add, pow_one,steps,ex_convolve_right,mul_assoc]))
  simp only [sum_range_one,steps,Law.ex_pure,lengthWeight,pow_zero,mul_one] at eq
  linarith only [eq]

theorem geometric_renewal_right (ha : 1 < a) (f : G → ℝ) :
    (geometric σ ha).ex f =
      (1/a)*f 1 + survival a * (convolve (geometric σ ha) σ).ex f := by
  rw [ex_convolve]
  have tail := (ex_geometric σ ha (fun b => σ.ex fun s => f (b*s))).mul_left (survival a)
  have eq := ((hasSum_nat_add_iff' 1).mpr (ex_geometric σ ha f)).unique
    (tail.congr_fun (g := fun n => lengthWeight a (n+1) * (steps σ (n+1)).ex f) (by
      intro n
      rw [lengthWeight_add, pow_one,steps_succ_right,ex_convolve,mul_assoc]))
  simp only [sum_range_one,steps,Law.ex_pure,lengthWeight,pow_zero,mul_one] at eq
  linarith only [eq]

end BabaiDiameter
