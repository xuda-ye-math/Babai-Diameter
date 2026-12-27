import BabaiDiameter.OrbitSize.Atom

/-! The probability of noncommutation is subadditive under taking a commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open OrbitSize
open scoped commutatorElement
variable {H G : Type*} [Group H] [Fintype H] [Group G]
  (p : H →* G) (x y t : H)

noncomputable def frequency (p : H →* G) (x y : H) :=
  (unif H).pr (fun g => ¬ Commute (p x) (MulAut.conj (p g) (p y)))

theorem frequency_eq : frequency p x y =
    (unif H).pr (fun g => ⁅p x,p g*p y*(p g)⁻¹⁆ ≠ 1) := by
  simp only [frequency,MulAut.conj_apply,ne_eq,commutatorElement_eq_one_iff_commute]

omit [Fintype H] in
theorem nested (a b c : H) : MulAut.conj (p a) (MulAut.conj (p b) (p c)) =
    MulAut.conj (p (a*b)) (p c) := by
  rw [map_mul p,map_mul]
  rfl

theorem frequency_left : frequency p ⁅x,t⁆ y ≤ 2*frequency p x y := by
  let E := fun g => ¬ Commute (p x) (MulAut.conj (p g) (p y))
  have sub : ∀ g, ¬ Commute (p ⁅x,t⁆) (MulAut.conj (p g) (p y)) → E g ∨ E (t⁻¹*g) := by
    intro g ne
    by_contra no
    simp only [E,not_or,not_not] at no
    have ct := no.2.map (MulAut.conj (p t))
    rw [nested,mul_inv_cancel_left] at ct
    apply ne
    rw [map_commutatorElement,
      show ⁅p x,p t⁆ = p x*(MulAut.conj (p t) (p x))⁻¹ by
        simp only [commutatorElement_def,MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc]]
    exact no.1.mul_left ct.inv_left
  apply ((unif H).pr_le_add (F:=E) (G:=fun g => E (t⁻¹*g)) sub).trans_eq
  rw [left t⁻¹ E,two_mul]
  rfl

theorem frequency_right : frequency p x ⁅y,t⁆ ≤ 2*frequency p x y := by
  let E := fun g => ¬ Commute (p x) (MulAut.conj (p g) (p y))
  have sub : ∀ g, ¬ Commute (p x) (MulAut.conj (p g) (p ⁅y,t⁆)) → E g ∨ E (g*t) := by
    intro g ne
    by_contra no
    simp only [E,not_or,not_not] at no
    apply ne
    rw [map_commutatorElement,
      show ⁅p y,p t⁆ = p y*(MulAut.conj (p t) (p y))⁻¹ by
        simp only [commutatorElement_def,MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc],
      map_mul,map_inv,nested]
    exact no.1.mul_right no.2.inv_right
  apply ((unif H).pr_le_add (F:=E) (G:=fun g => E (g*t)) sub).trans_eq
  rw [right t E,two_mul]
  rfl

end BabaiDiameter.Natural
