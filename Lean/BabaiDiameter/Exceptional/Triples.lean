import BabaiDiameter.Exceptional.Root
import BabaiDiameter.CrossDegree.Polarized

/-! A three-parameter unipotent group with the small Ree multiplication law. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open scoped commutatorElement

theorem triples [Finite K] (u : K → K → K → G) (σ : K → K)
    (zero : σ 0 = 0)
    (mul : ∀ t b c s v w, u t b c * u s v w =
      u (t+s) (b+v+σ t*s) (c+w-b*s+σ t*s^2))
    (faith : ∀ c, u 0 0 c = 1 → c = 0)
    (h : Sections.Degree G d) : Nat.card K ≤ d^2 := by
  apply CrossDegree.polarized h (fun t => u t 0 0) (fun b => u 0 b 0)
    (u 0 0) (fun t b => b*t) _ _ faith
  · intro t b
    rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
    simp [mul,zero]
  · intro b hb c
    exact ⟨c/b,mul_div_cancel₀ _ hb⟩
  · intro a b
    rw [mul]
    simp [zero]
  · intro a b
    rw [mul]
    simp [zero]

end BabaiDiameter.Exceptional
