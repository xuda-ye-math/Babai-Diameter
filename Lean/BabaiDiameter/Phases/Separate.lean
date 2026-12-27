import BabaiDiameter.Phases.Rounding

/-! Distinct roots of the same order are quantitatively separated. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}

open Complex
theorem isolated (p : 0 < n) (h : a^n = 1) (small : (n:ℝ)*‖a-1‖ < 2) : a = 1 := by
  have u := norm_eq_one_of_pow_eq_one h p.ne'
  have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  have m : |(n:ℝ)*a.arg| < Real.pi := by
    rw [abs_mul,abs_of_pos nn]
    linarith only [mul_le_mul_of_nonneg_left (chord u) nn.le,
      mul_lt_mul_of_pos_left small Real.pi_pos]
  have z : exp ((n:ℂ)*(Complex.I*a.arg)) = exp 0 := by
    rw [exp_nat_mul,polar u,h,exp_zero]
  have t : ((n:ℂ)*(Complex.I*a.arg)).im = (n:ℝ)*a.arg := by simp
  have e := exp_inj_of_neg_pi_lt_of_le_pi
    (t.symm ▸ (abs_lt.mp m).1 : -Real.pi < ((n:ℂ)*(Complex.I*a.arg)).im)
    (by rw [t]; exact (abs_lt.mp m).2.le)
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) z
  have eq := (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr p.ne')
  exact (polar u).symm.trans (by rw [eq,exp_zero])

theorem separate (p : 0 < n) (h : a^n = 1) (k : b^n = 1)
    (small : (n:ℝ)*‖a-b‖ < 2) : a = b := by
  have u := norm_eq_one_of_pow_eq_one k p.ne'
  have ne : b ≠ 0 := norm_ne_zero_iff.mp (u ▸ one_ne_zero)
  apply (div_eq_one_iff_eq ne).mp
  apply isolated p (by rw [div_pow,h,k,div_one])
  rwa [div_sub_one ne,norm_div,u,div_one]

end BabaiDiameter.Phases
