import BabaiDiameter.Uniform.Finite

/-! A representation bound on the middle coordinates also controls the full rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

theorem two_power (hd : 0 < d) : 2 * (2*d^2)^2 + 1 ≤ (2*d)^4 := by
  have h := Nat.pow_le_pow_left (show 1 ≤ d from hd) 4
  nlinarith

theorem middle_power (hq : 0 < q) (hn : 3 ≤ n)
    (le : q^(n-2) ≤ (2*d^2)^2) : q^n ≤ (2*d)^12 := by
  have pos : 0 < d := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst d
    exact (Nat.pow_pos hq (n:=n-2)).not_ge (by simpa using le)
  calc
    _ ≤ q^((n-2)*3) := Nat.pow_le_pow_right hq (by omega)
    _ ≤ ((2*d)^4)^3 := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le.trans (by have := two_power pos; omega)) _
    _ = _ := by rw [← pow_mul]

theorem low_power (hd : 0 < d) (le : q ≤ 2 * (2*d^2)^2 + 1) : q^2 ≤ (2*d)^12 := by
  apply (Nat.pow_le_pow_left (le.trans (two_power hd)) 2).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by positivity) (by decide)

end BabaiDiameter.Uniform
