import BabaiDiameter.Blocks.Induced
import BabaiDiameter.Diagonal.Crossing

/-! The pattern of significant entries of a unitary matrix. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}

def Follows (e : I → J) (σ : Equiv.Perm J) (A : Matrix I I ℂ) (τ : ℝ) : Prop :=
  ∀ i j, e i ≠ σ (e j) → ‖A i j‖ ≤ τ

theorem unit_col (h : A ∈ unitaryGroup I ℂ) (j : I) : ∑ i, ‖A i j‖^2 = 1 :=
  (isDiagonalization_one h).sum_norm_sq_col j

theorem unit_row (h : A ∈ unitaryGroup I ℂ) (i : I) : ∑ j, ‖A i j‖^2 = 1 := by
  have a : Aᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem h
  simpa only [conjTranspose_apply,norm_star] using unit_col a i

theorem unit_entry (h : A ∈ unitaryGroup I ℂ) (i j : I) : ‖A i j‖ ≤ 1 :=
  (norm_apply_le_opNorm _ i j).trans (opNorm_le_one_of_unitary h)

omit [DecidableEq I] in
theorem prominent {v : I → ℂ} (small : (Fintype.card I:ℝ)*τ^2 < 1)
    (unit : ∑ i, ‖v i‖^2 = 1) : ∃ i, τ < ‖v i‖ := by
  by_contra! no
  have b : ∑ i, ‖v i‖^2 ≤ ∑ _i : I, τ^2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (no i) _
  rw [unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b
  exact small.not_ge b

theorem pattern [Finite J] {r : I → I → Prop} (onto : Function.Surjective e)
    (eq : ∀ i j, e i = e j ↔ Relation.EqvGen r i j) (refl : ∀ i, r i i)
    (u : A ∈ unitaryGroup I ℂ) (small : (Fintype.card I:ℝ)*τ^2 < 1)
    (next : ∀ i j x y, τ < ‖A i x‖ → τ < ‖A j y‖ → r x y → r i j) :
    ∃ σ : Equiv.Perm J, Follows e σ A τ := by
  obtain ⟨σ,h⟩ := induced (T:=fun i j => τ < ‖A i j‖) onto eq refl
    (fun i => prominent (v:=A i) small (unit_row u i))
    (fun j => prominent (v:=fun i => A i j) small (unit_col u j)) next
  exact ⟨σ,fun i j ne => le_of_not_gt fun b => ne (h _ _ b)⟩

end BabaiDiameter.Blocks
