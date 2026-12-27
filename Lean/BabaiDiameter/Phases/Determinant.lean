import BabaiDiameter.Phases.Separate

/-! A determinant-one unitary close to a scalar is close to a root of unity. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}

open Finset

omit [Fintype I] [DecidableEq I] in
theorem product_near {d : I → ℂ} (u : ∀ i, ‖d i‖ = 1) (v : ‖a‖ = 1)
    (p : ∀ i, ‖d i-a‖ ≤ δ) (S : Finset I) :
    ‖(∏ i ∈ S, d i) - a^S.card‖ ≤ S.card*δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ,pow_succ',add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (d i*a^S.card) _).trans
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,u,norm_pow,v,one_pow,mul_one,one_mul]
    exact add_le_add ih (p i)

theorem det_coord (u : U ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    (coord U A).det = A.det := by
  have m : Uᴴ*U = 1 := u.1
  rw [coord,det_mul,det_mul,mul_right_comm,← det_mul,m,det_one,one_mul]

theorem torsion [Nonempty I] (h : A ∈ unitaryGroup I ℂ) (v : ‖a‖ = 1)
    (q : A.det = 1) (close : (A - a • (1 : Matrix I I ℂ)).opNorm ≤ δ) :
    ∃ r : ℂ, r^(Fintype.card I) = 1 ∧ ‖r-a‖ ≤ 2*δ := by
  obtain ⟨U,u,d,t,e⟩ := spectral h
  have m : ∏ i, d i = 1 := by rw [← det_diagonal,← e,det_coord u,q]
  rw [← coord_dist u,e,coord_scalar u,smul_one_eq_diagonal,diagonal_sub] at close
  have p (i : I) : ‖d i-a‖ ≤ δ := by
    have g := (norm_apply_le_opNorm _ i i).trans close
    rwa [diagonal_apply_eq] at g
  apply root_near Fintype.card_pos v
  have b := product_near t v p univ
  rwa [card_univ,m,norm_sub_rev] at b

end BabaiDiameter.Phases
