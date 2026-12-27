import BabaiDiameter.Phases.Compression

/-! Radius arithmetic within the local kernel of the permutation action. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}

def Fixed (V : BallSystem G) (s Y : ℝ) (π : G → Equiv.Perm J) (n : ℕ) (x : G) : Prop :=
  Within V s Y n x ∧ π x = 1

variable {m l : ℕ} (h : Action V s Y L M e π)
include h
theorem fixed_one (n : ℕ) : Fixed V s Y π n 1 := ⟨h.toChart.id n,h.identity⟩

theorem Fixed.mono (p : Fixed V s Y π n x) (le : n ≤ m) :
    Fixed V s Y π m x := ⟨h.toChart.mono p.1 le,p.2⟩

theorem Fixed.inv (p : Fixed V s Y π n x) (le : n ≤ 90) :
    Fixed V s Y π n x⁻¹ :=
  ⟨V.inv p.1,by rw [h.inv (h.toChart.mono p.1 le),p.2,inv_one]⟩

theorem Fixed.mul (p : Fixed V s Y π n x) (q : Fixed V s Y π m y)
    (a : n < l) (b : m < l) (c : l ≤ 90) : Fixed V s Y π l (x*y) := by
  have t := h.toChart
  have u := t.mul p.1 q.1 a b
  exact ⟨u,by rw [h.mul (t.mono p.1 (a.le.trans c)) (t.mono q.1 (b.le.trans c))
    (t.mono u c),p.2,q.2,mul_one]⟩

theorem Fixed.conj (p : Fixed V s Y π n x) (q : Fixed V s Y π m y)
    (a : n+1 < l) (b : m+1 < l) (c : l ≤ 90) : Fixed V s Y π l (x*y*x⁻¹) :=
  Fixed.mul h (l:=l) (Fixed.mul h (l:=l-1) p q (by omega) (by omega) (by omega))
    (Fixed.inv h p (by omega)) (by omega) (by omega) c

theorem Fixed.follows (p : Fixed V s Y π n x) (le : n ≤ 90) :
    Follows e 1 (M x) (tiny Y 90) :=
  p.2 ▸ h.pattern x (h.toChart.mono p.1 le)

end BabaiDiameter.Phases
