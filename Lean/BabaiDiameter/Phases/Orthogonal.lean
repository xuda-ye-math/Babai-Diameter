import BabaiDiameter.Phases.Packing

/-! Different phase entries force small unnormalized Hilbert-Schmidt inner products. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}
variable {χ : J → G → ℂˣ}

open HS
theorem weak_orthogonality [Nonempty I]
    (p : A ∈ unitaryGroup I ℂ) (q : B ∈ unitaryGroup I ℂ)
    (u : U ∈ unitaryGroup I ℂ) (j : a^Fintype.card I = 1) (k : b^Fintype.card I = 1)
    (ne : a ≠ b) (x : (A*U - a • (U*A)).opNorm ≤ δ) (y : (B*U - b • (U*B)).opNorm ≤ δ)
    (small : (Fintype.card I:ℝ)^2 * δ ≤ 1/2) : ‖pair A B‖ ≤ 1/2 := by
  have lb := le_of_not_gt (mt (separate Fintype.card_pos j k) ne)
  have v := Complex.norm_eq_one_of_pow_eq_one j Fintype.card_pos.ne'
  have b := pair_bound p q u v x y
  linarith only [small,mul_le_mul_of_nonneg_right lb (norm_nonneg (pair A B)),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

theorem System.orthogonal (h : System V s Y L M e π χ) (p : Pair V s Y L π x z)
    (q : Pair V s Y L π y z) (ne : χ j ⁅x,z⁆ ≠ χ j ⁅y,z⁆) :
    ‖pair (part e j (M x)) (part e j (M y))‖ ≤ 1/2 := by
  have t := h.toAction.toChart
  have i : Nonempty (Fiber e j) := Fintype.card_pos_iff.mp (dim_pos h.onto j)
  have d : (Fintype.card (Fiber e j):ℝ) ≤ Y := (Nat.cast_le.mpr (dim_le _)).trans t.size
  apply weak_orthogonality (part_unit _ _ _) (part_unit _ _ _) (part_unit _ _ _)
    (h.root _ j) (h.root _ j) (fun eq => ne (Units.ext eq)) (h.relation p j) (h.relation q j)
  exact (absorb_pow t.one (pow_le_pow_left₀ (Nat.cast_nonneg _) d 2)
    (by decide : 1+2 ≤ 120)).trans ((tiny_one t.one (by decide)).trans
    (one_div_le_one_div_of_le (by norm_num) t.two))

end BabaiDiameter.Phases
