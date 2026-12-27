import BabaiDiameter.Phases.Values

/-! Uniqueness of the rounded block phases at the working precision. -/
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

namespace System
variable (h : System V s Y L M e π χ)
include h

theorem unit (x : G) (j : J) : ‖value χ x j‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (h.root x j) (dim_pos h.onto j).ne'

theorem unit_diag (x : G) : diagonal (value χ x ∘ e) ∈ unitaryGroup I ℂ :=
  diag_unit.mpr (fun i => h.unit x (e i))

theorem equality {v : J → ℂ} (p : Valid V s Y L π x) (t : ∀ j, (v j)^(dim e j) = 1)
    (c : (M x - diagonal (v ∘ e)).opNorm ≤ tiny Y 110) (j : J) : value χ x j = v j := by
  have f := h.toAction.toChart
  have a := h.close x p
  rw [opNorm_sub_comm] at a
  have b := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add a c)
  obtain ⟨i,rfl⟩ := h.onto j
  have u := (norm_apply_le_opNorm _ i i).trans b
  rw [Matrix.sub_apply,diagonal_apply_eq,diagonal_apply_eq,Function.comp_apply,Function.comp_apply] at u
  have r := u.trans (Diagonal.budget f.one f.two
    (tiny_le f.one (by decide : 100+1 ≤ 140)) (tiny_le f.one (by decide : 100+1 ≤ 110)))
  apply separate (dim_pos h.onto _) (h.root _ _) (t _)
  have le := (Nat.cast_le (α:=ℝ)).mpr (dim_le (e:=e) (e i))
  have d := (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (dim e (e i)))).trans
    (absorb f.one (le.trans f.size) (by decide : 2 < 100))
  exact d.trans_lt ((f.strict (by decide)).trans (by norm_num))

theorem valid_one : Valid V s Y L π 1 :=
  ⟨L.one_mem,1,1,fixed_one h.toAction _,fixed_one h.toAction _,by simp⟩

theorem identity (j : J) : χ j 1 = 1 := by
  apply Units.ext
  apply h.equality (v:=fun _ => 1) h.valid_one (fun _ => one_pow _)
  rw [h.model.identity,show (fun _ : J => (1:ℂ)) ∘ e = (fun _ => 1) from rfl,
    diagonal_one,sub_self,opNorm_zero]
  exact (positive h.toAction.toChart.one _).le

end System

end BabaiDiameter.Phases
