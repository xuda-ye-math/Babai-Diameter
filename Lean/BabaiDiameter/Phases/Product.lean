import BabaiDiameter.Phases.Fixed

/-! Products of unitary compressions approximate the multiplication on each fiber. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}

variable {m : ℕ} (h : Action V s Y L M e π)
include h

omit [DecidableEq J] in
theorem leakage : (Fintype.card I:ℝ)*tiny Y 90 ≤ tiny Y 85 :=
  absorb h.toChart.one h.size (by decide)

theorem part_close (p : Fixed V s Y π n x) (l : n ≤ 90) (j : J) :
    (part e j (M x) - corner e j (M x)).opNorm ≤ tiny Y 160 := by
  have f := h.toChart
  have t := (small_cross j (p.follows h l) (positive f.one 90).le).cross ()
  have u := unit_relabel (orderAt e j) (f.unit p.1 (l.trans (by decide)))
  apply (corner_polar u (t.2.trans (leakage h))).trans
  rw [tiny_sq]
  exact tiny_le f.one (by decide)

theorem part_product (p : Fixed V s Y π n x) (q : Fixed V s Y π m y)
    (l : n ≤ 90) (r : m ≤ 90) (j : J) :
    (part e j (M x)*part e j (M y) - corner e j (M (x*y))).opNorm ≤ tiny Y 160 := by
  have f := h.toChart
  have t := (small_cross j (p.follows h l) (positive f.one 90).le).cross ()
  have s := (small_cross j (q.follows h r) (positive f.one 90).le).cross ()
  have u := unit_relabel (orderAt e j) (f.unit p.1 (l.trans (by decide)))
  have v := unit_relabel (orderAt e j) (f.unit q.1 (r.trans (by decide)))
  have a := corner_close u v (t.1.trans (leakage h)) (t.2.trans (leakage h))
    (s.2.trans (leakage h))
  rw [submatrix_mul_equiv,tiny_sq] at a
  have b := (corner_bound e j _ _).trans
    (f.approx p.1 q.1 (l.trans_lt (by decide)) (r.trans_lt (by decide)))
  rw [opNorm_sub_comm] at b
  apply ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add a b)).trans
  exact Diagonal.budget f.one f.two (absorb f.one (by linarith only [f.large]) (by decide))
    (tiny_le f.one (by decide))

end BabaiDiameter.Phases
