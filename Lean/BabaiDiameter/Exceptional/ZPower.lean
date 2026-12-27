import BabaiDiameter.Exceptional.Root

/-! Injective multiplicative weights produce a full torus of distinct eigenvalues. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

theorem weights [Finite K] (j : Kˣ → G) (z : K → G)
    (add : ∀ a b, z (a+b) = z a * z b)
    (faith : ∀ x, z x = 1 → x = 0)
    (m : ℕ)
    (bij : Function.Bijective (fun a : Kˣ => a^(m:ℤ)))
    (conj : ∀ a c, (j a)⁻¹ * z c * j a = z ((a:K)^m*c))
    (h : Sections.Degree G d) : Nat.card K ≤ 2*d^2+1 := by
  have inj : Function.Injective (fun a : Kˣ => (a:K)^m) := by
    intro a b eq
    apply bij.1
    simp only [zpow_natCast]
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using eq)
  have t := CrossDegree.torus h (fun a => (j a)⁻¹) z (fun a => (a:K)^m)
    add faith (fun a c => by rw [inv_inv,conj]) inj
  rw [Nat.card_eq_card_units_add_one]
  omega

end BabaiDiameter.Exceptional
