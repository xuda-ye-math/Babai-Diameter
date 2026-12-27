import BabaiDiameter.CrossDegree.Torus

/-! Counting distinct weights via the kernel of a power homomorphism. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

theorem weights {d : ℕ} (h : Sections.Degree G d)
    {K : Type*} [Field K] [Finite K]
    (f : Kˣ → G) (z : K → G) (s : Kˣ →* Kˣ)
    (zz : ∀ a b, z (a+b) = z a * z b) (faith : ∀ a, z a = 1 → a = 0)
    (conj : ∀ a k, f a * z k * (f a)⁻¹ = z (s a * k)) :
    Nat.card K ≤ Nat.card s.ker * d^2 + 1 := by
  have lift : ∀ u : s.range, ∃ a, s a = u.1 := fun u => u.2
  choose r eq using lift
  have q : Nat.card s.range ≤ d^2 := by
    apply torus h (fun u => f (r u)) z (fun u => (u.1 : K)) zz faith
    · intro u k
      rw [conj,eq]
    · exact fun i j e => Subtype.ext (Units.ext e)
  rw [Nat.card_eq_card_units_add_one,← Subgroup.card_ker_mul_card_range s]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ q) _

theorem power_weights {d m : ℕ} [NeZero m] (h : Sections.Degree G d)
    {K : Type*} [Field K] [Finite K]
    (f : Kˣ → G) (z : K → G)
    (zz : ∀ a b, z (a+b) = z a * z b) (faith : ∀ a, z a = 1 → a = 0)
    (conj : ∀ a k, f a * z k * (f a)⁻¹ = z ((a:K)^m * k)) :
    Nat.card K ≤ m * d^2 + 1 := by
  have a := weights h f z (powMonoidHom m) zz faith (by simpa using conj)
  exact a.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_rootsOfUnity K m)) _)

end BabaiDiameter.CrossDegree
