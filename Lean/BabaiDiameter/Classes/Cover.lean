import BabaiDiameter.Classes.Law

/-! All elements lift at a quadratic logarithmic cost if a nontrivial conjugacy class lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

variable [Finite G] [IsSimpleGroup G] {V : BallSystem H} {p : H →* P} {e : G →* P}
  {D : Subgroup H}

theorem cover (na : ¬ IsMulCommutative G) (size : log (Nat.card G) ≤ X)
    (big : 1 ≤ X) (n : x ≠ 1) (sn : 0 ≤ s)
    (lift : ∀ g, ∃ y ∈ V.sets s, y ∈ D ∧ p y = e (g*x*g⁻¹)) :
    ∀ w, ∃ y ∈ V.sets (33*X^2*s), y ∈ D ∧ p y = e w := by
  let : Fintype G := Fintype.ofFinite _
  have h : Through V p e D s (orbital x) := by
    intro z hz
    obtain ⟨g,_,rfl⟩ := Law.mem_support_map.mp hz
    exact lift g
  have f := ((mixing na size big n).run _).full (beats size big)
  have l := h.run sn ⌈32*X^2⌉₊
  have upper : (⌈32*X^2⌉₊:ℝ) ≤ 33*X^2 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*X^2),one_le_pow₀ big (n:=2)]
  exact fun w => l.mono (mul_le_mul_of_nonneg_right upper sn) w (f w)

end BabaiDiameter.Classes
