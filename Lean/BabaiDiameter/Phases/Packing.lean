import BabaiDiameter.Phases.Gram

/-! A unitary packing bound from the rank of the Gram matrix. -/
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

open HS Finset
variable {K : Type*} [Fintype K] (f : K → Matrix I I ℂ)
  (h : ∀ k, f k ∈ unitaryGroup I ℂ)
  (sep : ∀ i j, i ≠ j → ‖pair (f i) (f j)‖ ≤ 1/2)
include h sep

theorem trace_upper :
    ∑ i, ∑ j, ‖pair (f i) (f j)‖^2 ≤
      Fintype.card K*((Fintype.card I:ℝ)^2 + Fintype.card K*(1/2)^2) := by
  classical
  have row (i : K) : ∑ j, ‖pair (f i) (f j)‖^2 ≤
      (Fintype.card I:ℝ)^2 + Fintype.card K*(1/2)^2 := by
    have point (j : K) : ‖pair (f i) (f j)‖^2 ≤
        (if i=j then (Fintype.card I:ℝ)^2 else 0) + (1/2)^2 := by
      split
      · rename_i t
        rw [← t,diagonal_entry f h,Complex.norm_natCast]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rename_i t
        rw [zero_add]
        exact pow_le_pow_left₀ (norm_nonneg _) (sep _ _ t) _
    apply (sum_le_sum (s:=univ) fun j _ => point j).trans
    simp [sum_add_distrib]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun i _ => row i

theorem packing [Nonempty I] : Fintype.card K ≤ 2*Fintype.card I^2 := by
  have b := trace_lower f h
  rw [mul_pow,mul_comm] at b
  have l := (le_of_mul_le_mul_left b (by positivity)).trans (trace_upper f h sep)
  by_cases k : Fintype.card K = 0
  · simp [k]
  have pos : 0 < (Fintype.card K:ℝ) := by positivity
  rw [sq (Fintype.card K:ℝ)] at l
  have a := le_of_mul_le_mul_left l pos
  have c : (Fintype.card K:ℝ) ≤ 2*(Fintype.card I:ℝ)^2 := by linarith
  exact_mod_cast c

end BabaiDiameter.Phases
