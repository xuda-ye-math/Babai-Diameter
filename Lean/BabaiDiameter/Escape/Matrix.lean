import BabaiDiameter.Escape.Product

/-! Conjugated commutation tests are linear in the entries of one matrix. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Matrix Finset
open scoped commutatorElement
variable {G K I : Type*} [Group G] [Field K] [Fintype I]

theorem sandwich (A D B : Matrix I I K) (i j : I) :
    (A*D*B) i j = ∑ p : I × I, (A i p.1 * B p.2 j) * D p.1 p.2 := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

variable [DecidableEq I] (ρ : G →* Matrix I I K)

def entry (z : G) (p : I × I) (h : G) := ρ (h*z*h⁻¹) p.1 p.2

def test (x z : G) (p : I × I) (h : G) :=
  (ρ x * ρ (h*z*h⁻¹) - ρ (h*z*h⁻¹) * ρ x) p.1 p.2

theorem translate (x z : G) (p : I × I) (g : G) :
    ∃ c : I × I → K, ∀ h, test ρ x z p (g*h) = ∑ i, c i * entry ρ z i h := by
  refine ⟨fun i => (ρ x*ρ g) p.1 i.1 * ρ g⁻¹ i.2 p.2 -
      ρ g p.1 i.1 * (ρ g⁻¹*ρ x) i.2 p.2,fun h => ?_⟩
  have conj : ρ (g*h*z*(g*h)⁻¹) = ρ g * ρ (h*z*h⁻¹) * ρ g⁻¹ := by
    rw [show g*h*z*(g*h)⁻¹ = g*(h*z*h⁻¹)*g⁻¹ by simp only [_root_.mul_inv_rev,mul_assoc],
      map_mul,map_mul]
  rw [test,conj,Matrix.sub_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ g * _),sandwich,sandwich,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_mul,entry]

theorem test_nonzero (faithful : Function.Injective ρ) (x z g : G) :
    ⁅x,g*z*g⁻¹⁆ ≠ 1 ↔ ∃ p, test ρ x z p g ≠ 0 := by
  rw [Ne,commutatorElement_eq_one_iff_mul_comm,← faithful.eq_iff,map_mul ρ x,map_mul ρ (g*z*g⁻¹),← sub_eq_zero]
  constructor
  · intro ne
    by_contra! no
    exact ne (Matrix.ext fun i j => no (i,j))
  · rintro ⟨p,hp⟩ eq
    apply hp
    rw [test,eq,Matrix.zero_apply]

end BabaiDiameter.Escape
